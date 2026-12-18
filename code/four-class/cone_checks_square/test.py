"""Check simultaneous weights at two different centers."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'cone_checks_rank2'))
from check import *
def axis(v,d,s):
    if s==4:return M(v,d)
    out=Counter()
    def shift(w,x):
        for j in range(w-3*(d-1),w+3*d,6):
            if j:out[0 if j<0 else 2,0,abs(j)]+=x
    h=heads(v)
    shift(0,t(v)-h[1,0]-h[0,0]-h[2,0])
    for (m,c,k),x in v.items():
        if m in (0,2) and c==0:shift((m-1)*k,x)
        elif m==1:
            l=k-int(c==0)
            for j in range(abs(l-d)+1,l+d,2):out[1,c,j+int(c==0)]+=x
        else:out[m,c,k]+=d*x
    out[1,0,1]+=rank(out)-rank(out,1)
    return out
def case(s,d,a,t0,e,b,cut):
    rows=[]
    for side in (0,1):
        def ray(key):
            v=Counter({key:1})
            z=Counter()
            z['!',side]=v[E]
            for i in (1,2):z['=',str(side),i]=rank(v,i)-rank(v)
            for i,x in enumerate(physical(v)):z['+',side,i]=x
            out=orient(axis(v,e,t0),0,0,b) if side else orient(axis(v,d,s),1,0,a)
            for (m,c,k),x in out.items():
                if side:x=-x
                if k<=cut:z['=','out',m,c,k]+=x
                else:
                    z['=','count',m,c]+=x
                    z['=','mass',m,c]+=k*x
            return z
        rows.append(ray(E))
        for i,c in product(range(3),repeat=2):
            for k in range(1,cut+3*max(d,e)+4):
                x=ray((i,c,k))
                if k<=cut+3*max(d,e)+1:rows.append(x)
                elif k==cut+3*max(d,e)+2:rows.append(diff(x,last))
                else:assert diff(x,last)==rows[-1]
                last=x
    keys=sorted(set().union(*rows))
    for key in keys:
        if key[0] in '+!':rows.append({key:-1})
    return rows,keys
if __name__=='__main__':
    for s,d,e in product((4,6),range(2,6),range(2,6)):
        if s==6 and d>e:continue
        for a,b in product(range(2),repeat=2):
            for cut in (2,6,12):
                cert=fit(*case(s,d,a,6,e,b,cut))
                if cert:break
            else:print('failed',s,d,a,6,e,b,flush=True)
        print('done',s,d,e,flush=True)
