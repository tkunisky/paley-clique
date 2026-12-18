"""Two-variable Lobatto test with auxiliary coordinates eliminated after subdivision."""
import numpy as np
import sympy as sp
from math import comb,lcm
from fractions import Fraction as Q
from lobatto import blocks

def controls(sample,n):
    A=sp.Matrix([[comb(n,j)*i**j*(n-i)**(n-j) for j in range(n+1)] for i in range(n+1)])
    R=np.array([[Q(int(x.p),int(x.q)) for x in row] for row in (n**n*A.inv()).tolist()],object)
    vals=np.array([sample(Q(2*i,n)-1) for i in range(n+1)],object)
    return (R@vals.reshape(n+1,-1)).reshape(vals.shape)

def positive(a):
    # companion floor test, after rescaling to common integers
    n=len(a)
    assert (a.T==a).all()
    a=a*10**19//max(1,max(abs(x) for x in a.flat))-np.eye(n,dtype=object)*(n+1)**2
    while len(a):
        p=a[0,0]
        if p<=0:return False
        v=a[1:,0]
        a=a[1:,1:]-(v[:,None]*v[None,:])//p
    return True

def test_all(sample,n,M,lam,order,korder):
    from verify import integers
    inv=np.array([[Q(int(x.p),int(x.q)) for x in row] for row in sp.Matrix(M.tolist()).inv().tolist()],object)
    def pair(order):
        b,u=blocks(order)
        v=np.diag(np.array(u[1:],object),1)
        return np.diag(np.array(b,object)),v+v.T
    B,J=pair(order)
    assert korder==3
    v=Q(251,1000)
    u=v*(Q(25,4)-v)
    V=np.diag([Q(1),v,u])
    K=np.array([[0,v,0],[v,0,u],[0,u,0]],object)
    J2=J@np.diag([1/b for b in np.diag(B)])@J
    e=np.diag([1,0,0,0,0]).astype(object)
    K2=K@np.diag([1/b for b in np.diag(V)])@K
    def clear(X):
        d=lcm(*(int(z.denominator) for z in X.flat))
        return np.array([int(z*d) for z in X.flat],object).reshape(X.shape),d
    A,r=clear(inv)
    mass,b=clear(np.array([np.kron(V,B),np.kron(V,J),np.kron(K,B),
                            np.kron(V,J2),np.kron(K,J),np.kron(K2,B)]))
    memo=set()
    def test(row,d):
        key=(d,tuple(row.flat))
        if key in memo:return True
        q=row[:3,0,5:]
        g=q@A@q.T
        Y=row[:4,:5,:5]*(d*r)
        Y[0,0,0]-=g[0,0]
        Y[1,0,0]-=2*g[0,1]
        Y[2,0,0]-=2*g[0,2]
        full=sum(np.kron(mass[i],Y[i]) for i in range(3))
        full[::5,::5]-=g[1,1]*mass[3]+2*g[1,2]*mass[4]+g[2,2]*mass[5]
        full[:5,:5]-=b*Y[3]
        if not positive(full):return False
        memo.add(key)
        return True
    def visit(a,d,depth=0):
        if all(test(row,d) for row in a):return 1,depth
        assert depth<17 and test(a[0],d) and test(a[-1],d),depth
        left=[];right=[]
        while len(a):
            scale=1<<(len(a)-1)
            left.append(a[0]*scale);right.append(a[-1]*scale)
            a=a[1:]+a[:-1]
        i,u=visit(np.array(left),d<<n,depth+1)
        j,v=visit(np.array(right[::-1]),d<<n,depth+1)
        return i+j,max(u,v)
    print('signed',n,order,korder,visit(*clear(controls(sample,n))),len(memo),flush=True)
