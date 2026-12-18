"""Exact integer selections for a compressed quartic separator."""
from pathlib import Path
import sys
import numpy as np
from itertools import permutations
from quartic_geometry import Geometry,kind

def partitions(keys):
    ids={}
    groups=[]
    for k in keys:
        if k is None:groups.append(-1)
        else:groups.append(ids.setdefault(k,len(ids)))
    return np.array(groups),np.array([groups.index(i) for i in range(len(ids))])

def pattern(w,i,m):
    a=kind((),(0,)+w,m,True)
    assert a>0
    if a<=m:return w,i
    if i:return None
    if len(w)==2:return w,i
    assert len(w)==3
    return a,i

class Small:
    def __init__(self,m,n):
        self.m,self.n=m,n
        g=self.g=Geometry(m,True)
        ids,idx=partitions([pattern(w,i,m) for w in g.core for i in range(n)])
        r=len(idx)
        self.p=r
        self.core=idx
        self.ids=ids
        self.rows={}
        self.groups={}
        for k in (2,3,4):
            self.rows[k]=np.concatenate([np.arange(n)]+[n+j*g.p*n+idx for j in range(k)])
            self.groups[k]=np.concatenate([np.arange(n)]+[np.where(ids<0,-1,n+j*r+ids) for j in range(k)])
        # Parent sums must be functions of root and child sums.
        V=np.zeros((r,len(g.nodes[3])*n),int)
        for i,j in enumerate(ids):
            if j>=0:V[j,n*g.keep[i//n]+i%n]=1
        self.keep=V[:,self.rows[3]]
        assert np.array_equal(V,np.pad(self.keep,((0,0),(0,1)))[:,self.groups[3]])
        self.N=len(self.rows[2])
        self.past=[]
        for j in range(m):
            active=set(range(n))
            for hop in g.hops[j:]:
                for pos,u in enumerate(self.rows[2]):
                    a=hop[u//n]
                    if np.any((a>=0)&(a<=m)) or (u%n==0 and np.any(a>=0)):
                        active.add(pos)
            self.past.append(sorted(active))
        self.h=sum(map(len,self.past))
        self.next=self.past[0].copy()
        offset=self.N
        for prev,new in zip(self.past,self.past[1:]):
            self.next.extend([offset+prev.index(i) for i in new])
            offset+=len(prev)
        self.src=np.array([[int(w==()),int(len(w)==1)] for w in g.nodes[4]])
    def order(self,k,p):
        words=self.g.nodes[k]
        pos={w:i for i,w in enumerate(words)}
        a=[int(self.groups[k][self.n*pos[tuple(p[t] for t in words[x//self.n])]+x%self.n]) for x in self.rows[k]]
        assert sorted(a)==list(range(len(a)))
        if k==2:
            off=self.N
            for group in self.past:
                a.extend([off+group.index(a[z]) for z in group])
                off+=len(group)
        return np.array(a)
    def sym(self):
        n=self.n
        def move(p,x):
            w=self.g.core[x//n]
            return self.ids[n*self.g.core.index(tuple(p[k] for k in w))+x%n]
        K=[np.array([move((0,)+p,x) for x in self.core]) for p in permutations((1,2,3))]
        Z=[self.order(2,p)[self.N:]-self.N for p in ((0,1,2,3),(0,1,3,2))]
        return K,Z
    def restrict(self,k,A):
        # Check a full coefficient block before replacing it by its reduced block.
        ix=self.rows[k]
        B=A[np.ix_(ix,ix)]
        ids=self.groups[k]
        assert np.array_equal(A,np.pad(B,((0,1),(0,1)))[np.ix_(ids,ids)])
        return B

if __name__=='__main__':
    for m in (4,6,8):
        for n in (2,3,4):
            g=Small(m,n)
            for k in (2,3,4):g.order(k,(0,1,3,2))
            g.sym()
            rng=np.random.default_rng(23)
            T=rng.integers(1,100,(m+5,n,n))
            T[m+1:,1:]=0
            T[m+1:,:,1:]=0
            def mix(a):
                return (T[a]*(a>=0)[:,:,None,None]).transpose(0,2,1,3).reshape(len(a)*n,-1)
            for k in (2,3,4):g.restrict(k,mix(g.g.diag[k]))
            for j,hop in enumerate(g.g.hops):
                off=g.restrict(2,mix(hop))
                assert set(np.nonzero(off)[0])<=set(g.past[j])
            print(m,n,'branch separator',g.p,'memory',g.h,'tests',g.N+g.h,n+3*g.p,n+4*g.p)
