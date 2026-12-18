"""Vertex forms on a star of alternating paths."""
import numpy as np
from itertools import permutations
def alt(a,b,k):
    return tuple(([a,b]*k)[:k])
def move(w,p):
    return tuple(p[i] for i in w)
def trans(i,j):
    return tuple(j if a==i else i if a==j else a for a in range(4))
def reps(r):
    return [(i,j,t) for j in range(1,r+1) for i in range(1,j+1) for t in (0,1) if t or i>1]
class Star:
    def __init__(self,m,n,r=3):
        self.m,self.n,self.r=m,n,r
        self.patterns=reps(r)
        self.sizes=[1,4]+[12]*(m-1)+[24 if i==j else 48 for i,j,t in self.patterns]
        # side at a vertex separated by edge 0
        one=[((),k) for k in range(n)]
        for b in (1,2,3):
            for k in range(n):
                for l in range(1,max((m-1)//2,r if k==0 else 0)+1):
                    one.append((alt(b,0,l),k))
        pair=one+[((0,)+w,k) for w,k in one]
        self.p=len(pair)
        star=one[:n]
        for a in range(4):
            star+=[((a,)+move(w,trans(0,a)),k) for w,k in one]
        idx={x:i for i,x in enumerate(star)}
        self.idx=idx
        self.d=len(idx)
        assert len(star)==self.d
        self.perm=lambda p:np.array([idx[move(w,p),k] for w,k in star])
        self.order=lambda p:np.array([pair.index((move(w,p),k)) for w,k in pair])
        self.groups=[[self.order((0,)+s) for s in permutations((1,2,3))],
                     [self.order(p) for p in (tuple(range(4)),trans(2,3))]]
        self.edge=[np.array([idx[move(w,trans(0,a)),k] for w,k in pair]) for a in range(4)]
        self.inv=np.roll(self.edge[0],len(one))
        self.W=np.zeros((len(idx),2*n),int)
        for (w,k),i in idx.items():
            if len(w)<=1:self.W[i,len(w)*n+k]=1 if w else 4
        self.terms=[]
        def put(x,y,j,times=1,scalar=False):
            for k in range(1 if scalar else n):
                for h in range(1 if scalar else n):
                    self.terms.append((idx[x,k],idx[y,h],n*n*j+n*k+h,times))
        put((),(),0)
        shift=len(self.sizes)
        put((),(),shift,2)
        for a in range(4):
            put((),(a,),1)
            if a<2:put((),(a,),shift+1)
            for b in range(4):
                if b==a:continue
                for j in range(2,m+1):
                    x=alt(b,a,j//2)
                    y=alt(a,b,(j+1)//2)
                    put(x,y,j)
                    if a+b==1:put(x,y,shift+j)
                for c in set(range(4))-{a,b}:
                    for j,(s,t,e) in enumerate(self.patterns):
                        x=alt(b,a,s)
                        y=(a,)*e+alt(c,a,t)
                        put(x,y,m+1+j,1 if s==t else 2,True)
        from scipy.sparse import coo_matrix
        x,y,j,v=map(np.array,zip(*self.terms))
        self.map=coo_matrix((v,(x*self.d+y,j)),shape=(self.d**2,(shift+m+1)*n*n)).tocsr()
    def build(self,powers,R,T,K,Z):
        d=self.d
        identity=np.eye(d,dtype=int)
        from fractions import Fraction as Q
        v=np.concatenate([a.ravel() for a in powers]+[-t.ravel()*Q(1,12) for t in T])
        big=np.zeros((d,d),object);base=big.copy()
        for i,j,l,m in self.terms:
            big[i,j]+=v[l]*m
            if l<self.n**2*len(powers):base[i,j]+=v[l]*m
        W=self.W*Q(1,4)
        def term(ix,M):
            x=identity[:,ix]
            return x@M@x.T
        half=Q(1,2)
        base=(base+base.T)*half
        big=(big+big.T)*half
        children=[term(ix,K) for ix in self.edge]
        root=base+sum(children)-W@R@W.T
        branch=base+sum(children[1:])-term(self.inv,K)
        axis=big+sum(children[2:])+term(self.edge[1],Z)-term(self.inv,Z)
        return axis,branch,root
