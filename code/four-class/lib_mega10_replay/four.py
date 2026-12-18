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

def border(X,q):
    # Fraction-free Schur complement, eliminating the residuals in order.
    H=np.block([[X,q.T],[q,np.zeros((4,4),object)]])
    r=1
    for _ in range(len(X)):
        p=H[0,0]
        if p<=0:return None
        a=H[1:,0]
        H,rem=div_exact(H[1:,1:]*p-np.outer(a,a),r)
        assert not np.any(rem)
        r=p
    return -H,r

def div_exact(X,r):
    return X//r,X%r

def test_all(sample,n,M,lam,order,korder,mix):
    from verify import integers
    def pair(order):
        b,u=blocks(order)
        v=np.diag(np.array(u[1:],object),1)
        return np.diag(np.array(b,object)),v+v.T
    B,J=pair(order)
    assert korder==4
    from model import rule
    v,x,y=rule(mix)
    V=np.diag([Q(1),v,v*x,v*x*y])
    K=np.diag([v,v*x,v*x*y],1)
    K=K+K.T
    J2=J@np.diag([1/b for b in np.diag(B)])@J
    e=np.diag([1,0,0,0,0]).astype(object)
    K2=K@np.diag([1/b for b in np.diag(V)])@K
    def clear(X):
        d=lcm(*(int(z.denominator) for z in X.flat))
        return np.array([int(z*d) for z in X.flat],object).reshape(X.shape),d
    mass,b=clear(np.array([np.kron(k,h) for k in (V,K,K2) for h in (B,J,J2)]))
    memo=set()
    def test(row,d):
        key=(d,tuple(row.flat))
        if key in memo:return True
        q=row[:4,0,6:]
        assert not np.any(row[1:,6:,6:]) and not np.any(row[:,1:6,6:])
        pair=border(row[0,6:,6:],q)
        if pair is None:return False
        g,r=pair
        Y=row[:5,:6,:6]*r
        idx=[0,1,3,4]
        full=sum(np.kron(mass[j],Y[i]) for i,j in enumerate(idx))
        full[::6,::6]-=sum(g[i,j]*mass[a+b0] for i,a in enumerate(idx) for j,b0 in enumerate(idx))
        full[:6,:6]-=b*Y[4]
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
