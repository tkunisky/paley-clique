"""Rational Bernstein test for the piecewise linear kernel."""
import sys,json
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
here=Path(__file__).resolve().parent
def nodes(x0,x1,u0,u1):
    a,b=x0,x1
    for j in range(4):
        u=tuple(((3-j)*x+j*y)/3 for x,y in zip(u0,u1))
        t=(a,)*(3-j)+(b,)*j
        p,q,r=t
        yield (sum(t)/3,(p*q+p*r+q*r)/3,p*q*r,u)
def mid(x,y):
    return (x+y)/2
def bisect(box):
    a,b,u,v=box
    s=mid(a,b); w=tuple(map(mid,u,v))
    return (a,s,u,w),(s,b,w,v)
def check(obj):
    d=list(map(Q,obj['knots']))
    R=[tuple(map(Q,r)) for r in obj['R']]
    assert d[0]==0 and d[-1]==200 and len(d)==len(R)
    assert all(x<y for x,y in zip(d,d[1:])) and len(set(map(len,R)))==1
    a,b,c,e=(Q(n,10000) for n in obj['coeff'])
    assert min(a,b,c,e)>=0
    print('coefficients',a,b,c,e,flush=True)
    def pair(r,s):
        x,xx,xxx,u=r
        y,yy,yyy,v=s
        k=1-sum(p*q for p,q in zip(u,v))
        z=a*(x+y)/2+b*(xx+yy)/2+c*(xxx+yyy)/2+e*x*y
        return k>=0 and k*z>=(x+y)**2/4
    def step(I,J,n):
        if all(pair(r,s) for r,s in product(nodes(*I),nodes(*J))):return 1
        if n<=0:raise ValueError((I[:2],J[:2]))
        return sum(step(i,j,n-1) for i,j in product(bisect(I),bisect(J)))
    boxes=list(zip(d,d[1:],R,R[1:]))
    print('PASS, rectangles',sum(step(I,J,10) for k,I in enumerate(boxes) for J in boxes[:k+1]))
if __name__=='__main__':
    assert __debug__
    check(json.loads((here/sys.argv[1]).read_text(),parse_float=Q))
