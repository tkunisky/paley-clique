"""Root, branch, and axis templates on the degree-four tree."""
import numpy as np
from itertools import permutations,product

def swap(w,i,j):
    return tuple(j if a==i else i if a==j else a for a in w)

def kind(u,v,m,cubic):
    i=0
    while i<min(len(u),len(v)) and u[i]==v[i]:i+=1
    w=u[i:][::-1]+v[i:]
    if len(w)==4 and len(set(w))>=3:
        if len(set(w))==4:return m+4
        return m+3 if w[0]==w[3] else m+2
    if len(w)==3 and len(set(w))==3:return (m+1 if cubic else -1)
    return len(w) if len(w)<=m and len(set(w))<=2 else -1

class Geometry:
    def __init__(self,m,cubic):
        self.m=m
        self.cubic=cubic
        self.core=[()]+[tuple(([a,0]*m)[:d]) for d in range(1,m) for a in (1,2,3)]
        if cubic:self.core+=list(permutations((1,2,3),2))
        assert m>=4 and cubic
        self.core+=[w for w in product(range(4),repeat=3) if w[0]!=0 and w[0]!=w[1] and w[1]!=w[2] and w not in self.core]
        self.p=len(self.core)
        self.nodes={}
        self.diag={}
        for k,dirs in [(2,(2,3)),(3,(1,2,3)),(4,(0,1,2,3))]:
            nodes=[()]+[(a,)+swap(w,0,a) for a in dirs for w in self.core]
            self.nodes[k]=nodes
            M=np.array([[kind(u,v,m,cubic) for v in nodes] for u in nodes])
            for i in range(k):
                rg=slice(1+i*self.p,1+(i+1)*self.p)
                M[rg,rg]=-1
            self.diag[k]=M
        self.keep=[self.nodes[3].index(w) for w in self.core]
        self.hops=[]
        axis=self.nodes[2]
        for j in range(1,m+1):
            step=tuple(([0,1]*m)[:j])
            remote=[step+(swap(w,0,1) if j%2 else w) for w in axis]
            self.hops.append(np.array([[kind(u,v,m,cubic) for v in remote] for u in axis]))
        self.past=[]
        for j in range(m):
            active=sorted(set([0]+[int(i) for M in self.hops[j:] for i in np.where(M>=0)[0]]))
            self.past.append(active)
        self.N=len(axis)
        self.h=sum(map(len,self.past))
        # Coordinates are (current cell, stored coordinates at lags 1,...,m)
        self.next=self.past[0].copy()
        offset=self.N
        for prev,new in zip(self.past,self.past[1:]):
            self.next.extend([offset+prev.index(i) for i in new])
            offset+=len(prev)

if __name__=='__main__':
    for m in (4,6,8):
        g=Geometry(m,True)
        print(m,g.p,g.N,g.h,list(map(len,g.past)))
