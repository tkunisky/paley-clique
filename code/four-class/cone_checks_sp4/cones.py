"""Sp4 local action tests at the different centers, ordinary switch, and prior action."""
from reps import data
from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'cone_checks_square'))
from test import *
base=Path(__file__).resolve().parent
from fractions import Fraction as Q

@lru_cache(None)
def info(name):
    if name[0] in 'LQ':
        d=int(name[1])
        w=(2 if name[0]=='L' else 3)
        weights=Counter({w*i:1 for i in range(1-d,d,2)})
        mad=Q(sum(abs(i) for i in weights),d)
        return weights,Counter({d:1}),d,mad,(d-1)%2 if w==2 else 0
    a,b=map(int,name[1:])
    w,j,d,mad=data(a,b)
    width=4 if name[0]=='s' else 5
    return Counter({i*width:z for i,z in w.items()}),j,d,mad*width,(a+b)%2 if width==4 else 0

def act(v,name):
    if name[0]=='R':return R(v,int(name[1:]))
    if name[0]=='L':return M(v,int(name[1:]))
    if name[0]=='Q':return axis(v,int(name[1:]),6)
    weights,jordan,d,_,sign=info(name)
    out=Counter()
    def shift(w,x):
        for i,z in weights.items():
            u=w+i
            if u:out[0 if u<0 else 2,0,abs(u)]+=z*x
    h=heads(v)
    shift(0,t(v)-h[1,0]-h[0,0]-h[2,0])
    for (m,c,k),x in v.items():
        if m in (0,2) and c==0:shift((m-1)*k,x)
        elif m==1:
            l=k-int(c==0)
            b=c^sign
            for a,z in jordan.items():
                for j in range(abs(l-a)+1,l+a,2):out[1,b,j+int(b==0)]+=z*x
        else:out[m,c,k]+=d*x
    out[1,0,1]+=rank(out)-rank(out,1)
    return out

def cone(task,cut):
    kind,*a=task
    def row(side,key):
        v=Counter({key:1})
        z=Counter()
        z['!',side]=v[E]
        for j in (1,2):z['=',side,j]=rank(v,j)-rank(v)
        constraints=list(physical(v))
        if kind=='prior':
            which,w,name,i,c,b=a
            if side==which:
                v=orient(act(v,name),i,c,b)
                constraints.extend(physical(v))
                for step in w[::-1]:
                    v=detstep(v,step)
                    constraints.extend(physical(v))
            out=act(v,'R3' if side=='V' else 'L2')
        if kind=='move':
            x,y,i,j=a
            out=orient(act(v,x),1,0,i) if side=='V' else orient(act(v,y),0,0,j)
        if kind=='mixed':
            x,y=a
            out=act(v,x if side=='V' else y)
        if kind=='start':
            x,i=a
            out=act(v,x)
            constraints.extend(physical(out))
            constraints.append(t(out)-t(detstep(out,i)))
        for j,x in enumerate(constraints):z['+',side,j]=x
        if kind=='start':return z
        for (m,b,k),x in out.items():
            if side=='S':x=-x
            if k<=cut:z['=','out',m,b,k]+=x
            else:
                z['=','count',m,b]+=x
                z['=','mass',m,b]+=k*x
        return z
    rows=[]
    lim=cut+28
    for side in ('V' if kind=='start' else 'VS'):
        rows.append(row(side,E))
        for m,b in product(range(3),range(2)):
            for k in range(1,lim+3):
                x=row(side,(m,b,k))
                if k<=lim:rows.append(x)
                elif k==lim+1:rows.append(diff(x,last))
                else:assert diff(x,last)==rows[-1]
                last=x
    keys=sorted(set().union(*rows))
    for key in keys:
        if key[0] in '+!':rows.append({key:-1})
    return rows,keys
def tasks(letters):
    new=[s+str(a)+str(b) for s in letters for a in range(1,10) for b in range(a+1) if info(s+str(a)+str(b))[3]<6]
    for x in new:
        w,j,d,mad,sign=info(x)
        if mad/2<1+Q(sum(j.values()),d):
            for i in (1,3):yield ('start',x,i)
        for n in range(2,6):
            if mad*(n-1)<2*n and (n-1)*(d-max(w.values()))<2*d:
                yield ('mixed','R'+str(n),x)
        for y in new[:new.index(x)+1]+['L2','L3','L4','L5','Q2','Q3']:
            m=info(y)[3]
            if m*(mad-1)>=2*(mad+1) or mad*(m-1)>=2*(m+1) or 2/m+2/mad<=1:continue
            for i,j in product(range(2),repeat=2):yield ('move',x,y,i,j)
    for q in cases():
        if q[0]=='match' and q[3]=='M' and q[4]==2:
            for x in new:
                if info(x)[3]<Q(24,5):yield ('prior',*q[1:3],x,*q[5:])
if __name__=='__main__':
    letters=sys.argv[1]
    search='--fit' in sys.argv
    path=base/('proof-'+letters+'.jsonl')
    if not search:
        records={tuple(k):(cut,v) for k,cut,v in map(json.loads,path.read_text().splitlines())}
    done=Counter()
    for task in tasks(letters):
        if search:
            for cut in (3,7,14,24):
                cert=fit(*cone(task,cut))
                if cert:break
            else:
                print('FAILED',task,flush=True)
                continue
            with path.open('a') as f:f.write(json.dumps([task,cut,cert],separators=(',',':'))+'\n')
        else:cut,cert=records[task]
        verify(*cone(task,cut),cert)
        done[task[0],cut]+=1
        if sum(done.values())%50==0:print('verified',sum(done.values()),done,flush=True)
    print('totals',done,'expected',len(list(tasks(letters))))
