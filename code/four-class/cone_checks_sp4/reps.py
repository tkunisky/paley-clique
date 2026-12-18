"""Restrict Sp4(a,b), highest weight a>=b>=0, to two cocharacters."""
from collections import Counter
from fractions import Fraction

def character(a,b,u,v):
    def numerator(x,y):
        c=Counter()
        for i in (-1,1):
            for j in (-1,1):
                c[i*x*u+j*y*v]+=i*j
                c[i*y*u+j*x*v]-=i*j
        return Counter({k:z for k,z in c.items() if z})
    if v==0:
        def numerator(x,y):
            return Counter({x:y,-x:-y,y:-x,-y:x})
    N=numerator(a+2,b+1);D=numerator(2,1)
    out=Counter()
    while N:
        k=max(N)-max(D)
        t=N[max(N)]
        assert D[max(D)]==1 and t>0
        out[k]=t
        for l,z in D.items():
            N[k+l]-=t*z
            if not N[k+l]:del N[k+l]
    assert sum(out.values())==(a-b+1)*(b+1)*(a+2)*(a+b+3)//6
    return out

def data(a,b):
    w=character(a,b,1,0)
    ch=character(a,b,3,1)
    jordan=Counter({i+1:ch[i]-ch[i+2] for i in ch if i>=0 and ch[i]>ch[i+2]})
    d=sum(w.values())
    assert sum(i*z for i,z in jordan.items())==d
    assert 10*sum(i*i*z for i,z in w.items())==d*(a*(a+4)+b*(b+2))
    mad=Fraction(sum(abs(i)*z for i,z in w.items()),d)
    return w,jordan,d,mad
if __name__=='__main__':
    for a in range(1,11):
        for b in range(a+1):
            w,j,d,mad=data(a,b)
            if 4*mad<6:print(a,b,d,4*mad,5*mad,dict(j),dict(w))
