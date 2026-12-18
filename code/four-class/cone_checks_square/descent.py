"""Integer certificates extending the (3,2) predecessor and mark move to step six."""
from test import *
root=Path(__file__).resolve().parent
def mixed(side,w,d,i,c,a,cut):
    def row(branch,key):
        v=Counter({key:1})
        z=Counter()
        z['!',branch]=v[E]
        for j in (1,2):z['=',branch,j]=rank(v,j)-rank(v)
        constraints=list(physical(v))
        if side==branch:
            v=orient(axis(v,d,6),i,c,a)
            constraints.extend(physical(v))
            for j in w[::-1]:
                v=detstep(v,j)
                constraints.extend(physical(v))
        for j,x in enumerate(constraints):z['+',branch,j]=x
        out=R(v,3) if branch=='V' else M(v,2)
        for (m,b,k),x in out.items():
            if branch=='S':x=-x
            if k<=cut:z['=','out',m,b,k]+=x
            else:
                z['=','count',m,b]+=x
                z['=','mass',m,b]+=k*x
        return z
    rows=[]
    lim=cut+len(w)+3*d+5
    for branch in 'VS':
        rows.append(row(branch,E))
        for m,b in product(range(3),range(2)):
            for k in range(1,lim+3):
                x=row(branch,(m,b,k))
                if k<=lim:rows.append(x)
                elif k==lim+1:rows.append(diff(x,last))
                else:assert diff(x,last)==rows[-1]
                last=x
    keys=sorted(set().union(*rows))
    for key in keys:
        if key[0] in '+!':rows.append({key:-1})
    return rows,keys
def tasks():
    for s,d,a,e,b in product((4,6),(2,3),range(2),(2,3),range(2)):
        yield ('move',s,d,a,6,e,b)
    for q in cases():
        if q[0]=='match' and q[3]=='M' and q[4]<=3:
            yield ('prior',*q[1:3],*q[4:])
if __name__=='__main__':
    search='--fit' in sys.argv
    path=root/'proof.jsonl'
    if not search:
        records={tuple(k):(cut,v) for k,cut,v in map(json.loads,path.read_text().splitlines())}
    done=Counter()
    for task in tasks():
        fun=case if task[0]=='move' else mixed
        if search:
            for cut in (3,7,14,24):
                cert=fit(*fun(*task[1:],cut))
                if cert:break
            else:
                print('FAILED',task,flush=True)
                continue
            with path.open('a') as f:f.write(json.dumps([task,cut,cert],separators=(',',':'))+'\n')
        else:cut,cert=records[task]
        verify(*fun(*task[1:],cut),cert)
        done[task[0],cut]+=1
        if sum(done.values())%20==0:print('verified',sum(done.values()),flush=True)
    print('totals',done,'expected',len(list(tasks())))
    assert sum(done.values())==len(list(tasks()))
