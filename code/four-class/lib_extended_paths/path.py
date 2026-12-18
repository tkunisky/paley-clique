"""Longer paths, with the first seven slots and all lib_projection_slots inequalities unchanged."""
import numpy as np
from projection import coefs as old
from local import reps
def dimensions(r):
    assert r>=3
    return 56+1+r*(r+1)-6,r-2,len(reps(r))-3

def coefs(c,r):
    off,na,nh=dimensions(r)
    n=off+na+nh
    link,blocks=old(c)
    assert len(link)==70
    # First 56 columns, then the 7 common moments through length 3.
    # The alternating moment moves. The six nonalternating orbits stay consecutive.
    def remap(w):
        m=np.zeros((n,*w.shape[1:]),object)
        m[[*range(63),off,*range(off+na,off+na+6)]]=w
        return m
    blocks=list(map(remap,blocks))
    eq=np.eye(n,dtype=object)*c/c
    def forms(v):
        one,H,m3,z,a3,j,l,m1,m2,h6,z0,t0,j0,l0=v[:14]
        it=iter(v[56:off])
        alt=[one,c*one,c*c*one+H,a3]+list(v[off:off+na])
        J=c*a3+j
        C=c**3*one+2*c*H
        orbit=dict(zip(reps(r),[C+z,J,l]+list(v[off+na:])))
        def ent(i,k,t):
            if i>k:return ent(k,i,t)
            if i==0:return alt[k+t]
            if i==1 and not t:return alt[2] if k==1 else ent(1,k-1,1)
            return orbit[i,k,t]
        G,B=[np.array([[ent(i,k,t) for k in range(r+1)] for i in range(r+1)],object) for t in [0,1]]
        A,V=G.copy(),B.copy()
        A[1:3,1:3]=[[c*c*one+h6,c*alt[2]+t0],[c*alt[2]+t0,l0]]
        V[1:3,1:3]=[[C+z0,c*a3+j0],[c*a3+j0,next(it)]]
        for k in range(3,r+1):
            for D in (A,V):
                for i in range(1,k+1):D[i,k]=D[k,i]=next(it)
        assert next(it,None) is None
        out=[]
        for sign in [1,-1]:
            out.extend([A+sign*V,(G-A+sign*(B-V))[1:,1:]])
        extra=[]
        for i in range(2,r+1):
            d=A[1,i]+V[1,i-1]
            extra.append([2*(G[i,1]-c*alt[i]),G[i,2]+B[i-1,2],-c*G[i,1],
                          d-2*c*alt[i],V[1,i]+A[1,i-1]-c*(V[0,i]+A[0,i-1])-A[2,i]-V[2,i-1]+c*d])
        return *out,extra
    a,b,e,f,x=[np.array(z,object) for z in zip(*(forms(v) for v in eq))]
    # Replace the four principal submatrices of order three in lib_projection_slots.
    for m,new in zip(blocks[12:16],(a,b,e,f)):
        assert np.array_equal(m,new[:,:m.shape[1],:m.shape[2]])
    blocks[12:16]=[a,b,e,f]
    return remap(link),blocks,x

def row(c,u,e):
    return np.vstack([e[9],e[11],e[12]+c/2*e[5],e[14],e[15]-e[16]])
