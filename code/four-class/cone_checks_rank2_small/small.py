from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'cone_checks_rank2'))
from check import *
def test(d,e,cut):
    rows=[]
    for j in ('V','S'):
        def ray(key):
            v=Counter({key:1})
            z=Counter()
            z['!',j]=v[E]
            for i in (1,2):z['=',j,i]=rank(v,i)-rank(v)
            for i,x in enumerate(physical(v)):z['+',j,i]=x
            out=R(v,d) if j=='V' else M(v,e)
            for (m,c,k),x in out.items():
                if j=='S':x=-x
                if k<=cut:z['=','out',m,c,k]+=x
                else:
                    z['=','count',m,c]+=x
                    z['=','mass',m,c]+=k*x
            return z
        rows.append(ray(E))
        for i,c in product(range(3),repeat=2):
            for k in range(1,cut+11):
                a=ray((i,c,k))
                if k<=cut+8:rows.append(a)
                elif k==cut+9:rows.append(diff(a,last))
                else:assert diff(a,last)==rows[-1]
                last=a
    keys=sorted(set().union(*rows))
    for key in keys:
        if key[0] in '+!':rows.append({key:-1})
    return rows,keys
cases=[(3,3),(4,2),(2,3)]
if '--fit' in sys.argv:
    for d,e in cases:
        for cut in (2,4,8,16):
            rows,keys=test(d,e,cut)
            cert=fit(rows,keys)
            if cert:
                print(d,e,cut,cert)
                break
        else:print('failed',d,e)
else:
    records=json.loads(Path(__file__).with_suffix('.json').read_text())
    assert [(d,e) for d,e,_,_ in records]==cases
    for d,e,cut,cert in records:
        verify(*test(d,e,cut),cert)
        print('verified',d,e,'cut',cut)
