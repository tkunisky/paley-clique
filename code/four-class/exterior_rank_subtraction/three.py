"""Exact rank-three witness for moderate. Only Python's standard library."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb
import json
from pathlib import Path
assert __debug__
data=json.loads(Path(__file__).with_name('compact3_11.json').read_text(),parse_float=Q)
assert data['coeff']==[172,3300,25,15777]
def P(x,y):
    return (172*(x+y)+3300*(x*x+y*y)+25*(x**3+y**3)+31554*x*y)/Q(20000)
def bound(x,y):
    return 1-(x+y)**2/(4*P(x,y))
for x,y in combinations([Q(1,5),Q(2),Q(20)],2):
    assert max(bound(0,x),bound(0,y))<0
    margin=bound(0,x)*bound(0,y)-bound(x,y)
    assert margin>0
    print('projected pair',x,y,'negative by at least',margin)

def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
knots=data['knots']
V=data['R']
assert len(knots)==len(V)==11 and knots[0]==0 and knots[-1]==200
assert all(x<y for x,y in zip(knots,knots[1:]))
assert all(len(v)==3 and dot(v,v)<=1 for v in V)
# Inverse Bernstein evaluation at 0,1/4,...,1 times 36.
R=[[36,0,0,0,0],[-39,144,-108,48,-9],[26,-128,240,-128,26],
   [-9,48,-108,144,-39],[0,0,0,0,36]]
for i,row in enumerate(R):
    for j in range(5):
        assert dot(row,[comb(4,j)*k**j*(4-k)**(4-j) for k in range(5)])==36*256*(i==j)
def transform(M):
    return [[dot(row,col) for col in zip(*M)] for row in R]
def grid(i):
    return [[((4-k)*a+k*b)/Q(4) for a,b in zip([knots[i],*V[i]],[knots[i+1],*V[i+1]])]
            for k in range(5)]
def det(p,q):
    x,*u=p
    y,*v=q
    return (1-dot(u,v))*P(x,y)-(x+y)**2/4
def count(M,n=0):
    if min(map(min,M))>=0:return 1
    assert n<20
    left,right=[],[]
    while M:
        left.append(M[0])
        right.append(M[-1])
        M=[[(a+b)/2 for a,b in zip(u,v)] for u,v in zip(M,M[1:])]
    return count(list(zip(*left)),n+1)+count(list(zip(*right[::-1])),n+1)
total=0
for I,J in combinations_with_replacement(map(grid,range(10)),2):
    M=[[det(p,q) for q in J] for p in I]
    total+=count(transform(list(zip(*transform(M)))))
print('PASS dimension exactly three, leaves',total)
