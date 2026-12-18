"""All-length cone tests. Generate with --fit, verify without SciPy by default."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json, math, sys
from pathlib import Path
base=Path(__file__).resolve().parent
# Independent block formulas, cf. companion/mixed.py, companion/paths.py.
E=(3,0,1)
bits=list(product(range(2),repeat=3))
odd=[x for x in bits if sum(x)%2]
even=[x for x in bits if not sum(x)%2]

def rank(v,m=0):
    return sum(k*x for (i,c,k),x in v.items() if i==m)
def t(v):
    return rank(v)+v[E]
def heads(v):
    a=Counter()
    for (i,c,k),x in v.items():a[i,c]+=x
    return a
def detstep(v,j):
    d=odd[int(j)]
    h=heads(v)
    gain=t(v)-sum(h[i,c] for i,c in enumerate(d))
    out=Counter()
    for (i,c,k),x in v.items():
        if i==3 or c==2:out[i,c,k]+=x
        elif c!=d[i]:out[i,1-c,k+1]+=x
        elif k>1:out[i,1-c,k-1]+=x
    for i,c in enumerate(d):out[i,c,1]+=h[i,c]+gain-h[i,1-c]
    return out
def R(v,d):
    out=Counter()
    for (m,c,k),x in v.items():
        if m==3:out[E]+=d*x
        else:
            b=1-c if m==2 and d%2==0 and c!=2 else c
            for l in range(abs(k-d)+1,k+d,2):out[m,b,l]+=x
    return out
def M(v,d):
    # bad twist 0
    out=Counter()
    def shift(w,x):
        for j in range(w-2*(d-1),w+2*d,4):
            if j:out[0 if j<0 else 2,0,abs(j)]+=x
    h=heads(v)
    shift(0,t(v)-h[1,0]-h[0,0]-h[2,0])
    for (m,c,k),x in v.items():
        if m in (0,2) and c==0:shift((m-1)*k,x)
        elif m==1:
            l=k-int(c==0)
            b=(c^(d%2==0)) if c!=2 else 2
            for j in range(abs(l-d)+1,l+d,2):out[1,b,j+int(b==0)]+=x
        else:out[m,c,k]+=d*x
    out[1,0,1]+=rank(out)-rank(out,1)
    return out
def orient(v,i,c,a):
    perm=[0,1,2];perm[1],perm[i]=i,1
    flips=[a,c,a^c]
    return Counter({(perm[m] if m<3 else m,b^flips[m] if m<3 and b!=2 else b,k):x
                    for (m,b,k),x in v.items()})
def physical(v):
    h=heads(v)
    for d in even:yield t(v)-sum(h[i,c] for i,c in enumerate(d))
    for m in range(3):
        for c in range(2):yield v[m,c,1]

# Each test consists of equality fields, nonnegative fields, positive fields.
# 'end': descend from mixed cofactor, optional test for previous large dimension
# 'start': descend from preceding insertion
# 'match': exact three-factor test, word in order from mixed end.
def features(case,branch,key,cut):
    kind,side,w,op,*pars=case
    v=Counter({key:1})
    eq=[rank(v,i)-rank(v) for i in (1,2)]
    ge=list(physical(v))
    pos=[v[E]]
    if kind=='start' or kind=='match' and branch==side:
        d=pars[0]
        v=R(v,d) if op=='R' else M(v,d)
        if op=='M' and kind=='match':v=orient(v,*pars[1:])
        ge.extend(physical(v))
        for j in (w if kind=='start' else w[::-1]):
            u=detstep(v,j)
            if kind=='start':ge.append(t(v)-t(u))
            v=u
            ge.extend(physical(v))
    if kind=='end' and branch==side:
        u=v
        for j in w:
            a=detstep(u,j)
            ge.append(t(u)-t(a))
            u=a
            ge.extend(physical(u))
        h=heads(u)
        if op=='R':
            ge.extend(rank(u)-4*(h[i,0]+h[i,1]) for i in range(3))
        if op=='M':
            i,c=pars
            ge.append(5*rank(u)-12*(t(u)-h[i,c]))
    fields=Counter()
    for l,vals in zip('=+!',(eq,ge,pos)):
        for j,x in enumerate(vals):
            if x:fields[l,branch,j]=x
    if kind!='start':
        out=R(v,3) if branch=='V' else M(v,2)
        for (m,c,k),x in out.items():
            val=x if branch=='V' else -x
            if k<=cut:fields['=','out',m,c,k]+=val
            else:
                fields['=','count',m,c]+=val
                fields['=','mass',m,c]+=val*k
    return fields

def diff(a,b):
    c=Counter(a);c.subtract(b)
    return c

@lru_cache(maxsize=150)
def columns(case,branch,cut):
    if case[0] in ('match','end') and branch!=case[1]:
        case=('end','-', '', '-')
    lim=cut+len(case[2])+14
    rows=[]
    for m,c in product(range(3),repeat=2):
        for k in range(1,lim+3):
            row=features(case,branch,(m,c,k),cut)
            if k<=lim:rows.append(row)
            elif k==lim+1:rows.append(diff(row,last))
            else:assert diff(row,last)==rows[-1]
            last=row
    rows.append(features(case,branch,E,cut))
    return rows

def build(case,cut):
    rows=[]
    for b in ('V' if case[0]=='start' else 'VS'):
        common=case[0]!='start' and b!=case[1]
        rows.extend(columns(('end','-','','-') if common else case,b,cut))
    keys=sorted(set().union(*rows))
    for k in keys:
        if k[0] in '+!':rows.append({k:-1})
    return rows,keys
def verify(rows,keys,cert):
    u=Counter({tuple(k):v for k,v in cert})
    assert all(type(v)==int for v in u.values())
    assert sum(u[k] for k in keys if k[0]=='!')<0
    assert all(sum(v*u[k] for k,v in row.items())>=0 for row in rows)
def fit(rows,keys):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    idx={k:j for j,k in enumerate(keys)}
    r,c,x=zip(*[(i,idx[k],-v) for i,row in enumerate(rows) for k,v in row.items() if v]+[(len(rows),idx[k],1) for k in keys if k[0]=='!'])
    res=linprog(np.zeros(len(keys)),A_ub=csr_matrix((x,(r,c)),shape=(len(rows)+1,len(keys))),
                b_ub=[0]*len(rows)+[-1],bounds=(None,None),method='highs')
    if not res.success:return None
    for den in (100,10000,1000000):
        u=[Fraction(float(y)).limit_denominator(den) for y in res.x]
        factor=math.lcm(*(y.denominator for y in u))
        cert=[[k,int(z*factor)] for k,z in zip(keys,u) if z]
        try:verify(rows,keys,cert);return cert
        except AssertionError:pass
    return None

def paths(w):
    return [w+i for i in '0123' if not w.endswith(i)]
def cases():
    for w in paths(''):
        for y in paths(w):
            for z in paths(y):yield ('start','-',z,'R',2)
    for j in ('1','3'):yield ('start','-',j,'M',2)
    for side,alive in [('V',['','0','2','03','23','032','230','0320','2302']),('S',['','1','10','12','13'])]:
        for w in alive:
            for y in paths(w):
                if y not in alive:yield ('end',side,y,'-')
            if w or side=='S':
                yield ('end',side,w,'R')
                yield ('match',side,w,'R',3)
            for i,c in product(range(3),range(2)):
                if w and odd[int(w[-1])][i]==c:continue
                yield ('end',side,w,'M',i,c)
                for d,b in product((2,3,4),range(2)):
                    yield ('match',side,w,'M',d,i,c,b)
            for suffix in ['']+paths(w)+[z for y in paths(w) for z in paths(y)]:
                word=w if suffix=='' else suffix
                if word or side=='S':yield ('match',side,word,'R',2)

if __name__=='__main__':
    search='--fit' in sys.argv
    results={}
    if not search:
        for line in (base/'witnesses.jsonl').read_text().splitlines():
            case,cut,cert=json.loads(line);results[tuple(case)]=(cut,cert)
    done=Counter();failed=0
    for case in dict.fromkeys(cases()):
        if search:
            for cut in (5,10,20):
                rows,keys=build(case,cut)
                cert=fit(rows,keys)
                if cert is not None:break
            if cert is None:
                print('FAILED',case,flush=True);failed+=1;continue
            with (base/'witnesses.jsonl').open('a') as f:f.write(json.dumps([case,cut,cert],separators=(',',':'))+'\n')
        else:
            cut,cert=results[case]
            rows,keys=build(case,cut)
        verify(rows,keys,cert)
        done[case[0],case[3],cut]+=1
        if sum(done.values())%50==0:print('verified',sum(done.values()),'failures',failed,flush=True)
    print('total',sum(done.values()),'failures',failed,done)
