"""Rational checker for the two-weight, cubic projection certificate."""
from fractions import Fraction as Q
import math,json,sys
from pathlib import Path
import numpy as np
from geometry import Geometry
from lobatto import blocks
folder=Path(__file__).resolve().parent

def integers(M):
    den=1
    for x in M.flat:
        assert isinstance(x,(int,Q,np.integer))
        den=math.lcm(den,int(x.denominator) if isinstance(x,Q) else 1)
    return np.array([int(x*den) if isinstance(x,Q) else int(x)*den for x in M.flat],object).reshape(M.shape)

def pd(M):
    # Prove strict positivity by diagonal dominance after an integer congruence.
    assert np.all(M.T==M)
    try:
        F=np.array(M,float)
        L=np.linalg.cholesky(F/np.max(np.abs(F)))
        P=np.linalg.inv(L)
    except np.linalg.LinAlgError:
        return False
    W=np.array([int(round(x*10**10)) for x in P.flat],object).reshape(M.shape)
    D=W@M@W.T
    return np.all(2*np.diag(D)>np.abs(D).sum(axis=0))

def prove(B,depth=0):
    if all(pd(M) for M in B):return 1,depth
    assert depth<20 and pd(B[0]) and pd(B[-1]),depth
    left=[];right=[]
    while len(B):
        left.append(B[0]*(1<<(len(B)-1)))
        right.append(B[-1]*(1<<(len(B)-1)))
        B=B[1:]+B[:-1]
    a,b=prove(np.array(left),depth+1)
    c,d=prove(np.array(right[::-1]),depth+1)
    return a+c,max(b,d)

def bernstein(sample,d):
    # Interpolate polynomial matrices on [-1,1] by finite differences.
    Y=np.array([sample(Q(2*i,d)-1) for i in range(d+1)],object)
    coeff=[]
    basis=[Q(1)]
    while len(Y):
        while len(coeff)<len(basis):coeff.append(np.zeros_like(Y[0]))
        for j,a in enumerate(basis):coeff[j]+=a*Y[0]
        k=len(basis)
        p=[Q(0)]*(k+1)
        for j,a in enumerate(basis):
            p[j]-=a*(k-1)/k
            p[j+1]+=a*d/k
        basis=p
        Y=Y[1:]-Y[:-1]
    controls=np.array([sum(coeff[i]*Q(math.comb(j,i),math.comb(d,i)) for i in range(j+1))
                       for j in range(d+1)])
    print('Bernstein',d,controls.shape,'pieces and depth',prove(integers(controls)),flush=True)

def evaluate(v,coefs):
    p,q=Q(1),v
    M=p*coefs[0]
    for a in coefs[1:]:
        M=M+q*a
        p,q=q,2*v*q-p
    return M

def mix(pattern,powers):
    zero=np.zeros_like(powers[0])
    return np.block([[powers[k] if k>=0 else zero for k in row] for row in pattern])

def check_tree(g,powers,R,T,K,Z):
    n=2
    assert K.shape==(g.p*n,g.p*n) and Z.shape==(g.h*n,g.h*n)
    for k in (2,3,4):
        D=mix(g.diag[k],powers)
        for i in range(k):
            rg=slice(n+i*g.p*n,n+(i+1)*g.p*n)
            D[rg,rg]+=K
        if k==3:
            idx=[n*j+t for j in g.keep for t in range(n)]
            D[np.ix_(idx,idx)]-=K
        if k==4:
            W=np.kron(np.array([[int(len(w)==0),Q(int(len(w)==1),4)] for w in g.nodes[4]],object),np.eye(n,dtype=object))
            D=D-W@R@W.T
        if k==2:
            D[:n,:n]-=T[0]/6
            links=[]
            for j,(hop,idx) in enumerate(zip(g.hops,g.past),1):
                off=mix(hop[idx],powers)
                off[:n,:n]-=T[j]/12
                links.append(off)
            F=np.vstack(links)
            D=np.block([[D,F.T],[F,Z]])
            idx=[n*j+t for j in g.next for t in range(n)]
            assert len(set(idx))==g.h*n
            D[np.ix_(idx,idx)]-=Z
        print(('axis','branch','root')[k-2],D.shape,flush=True)
        assert pd(integers(D))

def check_signed(d,T,U,order):
    b,u=blocks(order)
    V=np.diag(u[1:],1)
    def chain(v):
        p,t=evaluate(v,d),evaluate(v,T)
        M=np.kron(np.diag(b),p+t)-np.kron(V+V.T,U)
        M[:2,:2]-=t
        return M
    bernstein(lambda v:evaluate(v,T),len(T)-1)
    bernstein(chain,len(d)-1)

def check_outer(c,theta,R,H,obj):
    alpha,pen,a,beta=obj['pars']
    assert beta>0 and pen>0 and (alpha-Q(3,4)*c*(1-c)*beta)*pen>(beta/8)**2
    x,=obj['x']
    (u,v),=obj['L']
    coeff=np.array(obj['coeff'],object)
    degree=len(coeff)-1
    assert degree>=2 and coeff.shape==(degree+1,4,4)
    assert pd(integers(R)) and pd(integers(R-coeff[0]+coeff[2]/2))
    def sample(s,interior):
        V=evaluate(s,coeff)
        t=2*s
        D=t-c
        W=np.array([[1,0],[D,0],[c,0],[0,c]],object)
        k=a*(1-c*c+3*c*D)/4+x*(1-c*c)*D/2-alpha*D-c*(t*t-c*c)*pen
        k+=6*theta*(c**3+(2*c-1)*c*D)
        cross=v*D-u+Q(3,4)*c*x*D
        I=W.T@(R-H)@W+np.array([[k+2*u*D,cross],[cross,-2*v]])
        E=R[2:,2:]-H[2:,2:]-np.array([[a+beta*t,x],[x,Q(0)]])
        if interior:return np.block([[V,R@W],[W.T@R,I]])
        return np.block([[V,R[:,2:]],[R[2:,:],E]])
    for flag in (True,False):bernstein(lambda s:sample(s,flag),degree)

def check(obj):
    c,m,theta=obj['c'],obj['m'],obj['theta']
    print('target',c,'degree',m,'theta',float(theta),flush=True)
    assert Q(1,2)<c<1 and obj['n']==2 and theta>=0 and obj['cubic'] and m>=3
    A,B,C,U,d,T,R,K,Z=[np.array(obj[k],object) for k in ('A','B','C','U','d','T','R','K','Z')]
    assert d.shape==T.shape==(m+1,2,2)
    for M in [A,B,C,U,R,K,Z,*d,*T]:assert np.all(M.T==M)
    H=np.block([[A+U/3,B/2],[B/2,C-4*U/3]])
    powers=[A+C/4-d[0],(B-d[1])/4,C/16-d[2]/12]+[-x/12 for x in d[3:]]
    powers.append(np.diag([-theta/4,Q(0)]))
    check_tree(Geometry(m,True),powers,R,T,K,Z)
    check_signed(d,T,U,obj['order'])
    check_outer(c,theta,R,H,obj)
    print('PASS',c,flush=True)

if __name__=='__main__':
    assert __debug__
    check(json.loads((folder/sys.argv[1]).read_text(),parse_float=Q))
