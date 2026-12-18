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
    r=Q(25,4)-v
    V=np.diag(np.array([Q(1),v,v*r],object))
    K=np.array([[0,v,0],[v,0,v*r],[0,v*r,0]],object)
    J2=J@np.diag([1/b for b in np.diag(B)])@J
    e=np.diag([1,0,0,0]).astype(object)
    K2=K@np.diag([1/b for b in np.diag(V)])@K
    memo=set()
    def test(row):
        key=tuple(row.flat)
        if key in memo:return True
        L,H,W,T=row
        q=np.stack([L[0,4:],H[0,4:],W[0,4:]])
        g=q@inv@q.T
        corr=g[0,0]*B+2*g[0,1]*J+g[1,1]*J2
        block=np.kron(B,L[:4,:4])+np.kron(J,H[:4,:4])-np.kron(corr,e)
        extra=2*g[0,2]*B+2*g[1,2]*J
        full=np.kron(V,block)+np.kron(K,np.kron(B,W[:4,:4])-np.kron(extra,e))
        full-=g[2,2]*np.kron(K2,np.kron(B,e))
        full[:4,:4]-=T[:4,:4]
        if not positive(integers(full)):return False
        memo.add(key)
        return True
    def visit(a,depth=0):
        if all(test(row) for row in a):return 1,depth
        assert depth<17 and test(a[0]) and test(a[-1]),depth
        left=[];right=[]
        while len(a):
            left.append(a[0]);right.append(a[-1])
            a=(a[1:]+a[:-1])*Q(1,2)
        i,u=visit(np.array(left),depth+1)
        j,v=visit(np.array(right[::-1]),depth+1)
        return i+j,max(u,v)
    print('signed',n,order,korder,visit(controls(sample,n)),len(memo),flush=True)
