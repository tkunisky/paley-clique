"""Worst-phase trace moments and rational four-node comparisons."""
from fractions import Fraction as Q
from collections import Counter
from math import comb
from functools import lru_cache
N=15
def walks(delta,valid):
    A=Counter({(0,0):1})
    out=[]
    for j in range(N+1):
        out.append(Q(A[0,0]))
        B=Counter()
        for (a,b),val in A.items():
            for i,k in delta:
                if valid(a+i,b+k):B[a+i,b+k]+=val
        A=B
    return out

def scale(M,x):return [v*x**i for i,v in enumerate(M)]
def add(A,B):return [sum(comb(i,j)*A[j]*B[i-j] for j in range(i+1)) for i in range(N+1)]
@lru_cache(None)
def law(y):
    su=walks([(1,0),(-1,1),(0,-1),(-1,0),(1,-1),(0,1)],lambda a,b:min(a,b)>=0)
    sp=walks([(1,0),(-1,0),(0,1),(0,-1)],lambda a,b:a>=b>=0)
    us=[Q(comb(i,i//2),i//2+1) if i%2==0 else Q(0) for i in range(N+1)]
    K2=scale(add(add(us,us),su),Q(1,4))
    K3=scale(add(add(sp,sp),su),Q(1,4))
    M=add(K2,scale(K3,y))
    assert M[2]==(1+y*y)/4 and M[3]==(1+y**3)/32
    assert M[4]==Q(23,128)+3*y*y/8+3*y**4/16
    assert M[5]==Q(35,512)*(1+y**5)+Q(10,128)*(y**2+y**3)
    return M
def verify(y,excess,A):
    b=(5+7*y)/2
    M=law(y)
    v=M[2]+excess
    assert M[0]==1 and M[1]==0 and 0<A<v<b*b
    H=M[2:4]+[M[i]-b*b*M[i-2] for i in range(4,N+1)]
    D=len(H)+1
    p=[v,0,-b*b*A]+[Q(0)]*(D-2)
    for i,u in enumerate(H):
        p[i]-=u
        p[i+2]+=A*u
    row=[sum(p[i]*comb(j,i)/comb(D,i)/b**i for i in range(j+1)) for j in range(D+1)]
    def prove(r,n=0):
        if min(r)>0:return 1
        if r[0]<=0 or r[-1]<=0 or n>18:return 0
        a=[];c=[]
        while r:
            a.append(r[0]);c.append(r[-1])
            r=[(x+y)/2 for x,y in zip(r,r[1:])]
        x=prove(a,n+1)
        if not x:return 0
        z=prove(c[::-1],n+1)
        return x+z if z else 0
    return prove(row)
if __name__=='__main__':
    for y in [Q(0),Q(9,50),Q(1,5)]:
        print('y',y,'moments',*law(y))
        for e in [Q(1,1000),Q(8,10000),Q(6,10000)]:
            lo,hi=0,2500
            while hi-lo>1:
                j=(hi+lo)//2
                if verify(y,e,Q(j,10000)):lo=j
                else:hi=j
            A=Q(lo,10000)
            n=verify(y,e,A)
            assert n
            print('excess',e,'A',A,'decimal',float(A),'pieces',n)
