"""Other different-center pairs. Include both orders by symmetry."""
from cones import *
def old():
    for a in range(2,6):
        for b in range(2,a+1):
            x,y='L'+str(a),'L'+str(b)
            m,n=info(x)[3],info(y)[3]
            if m*(n-1)>=2*(n+1) or n*(m-1)>=2*(m+1) or 2/m+2/n<=1:continue
            for i,j in product(range(2),repeat=2):
                if a==b==2 and i==j:continue
                yield ('move',x,y,i,j)
if __name__=='__main__':
    path=base/'old.jsonl'
    if '--fit' in sys.argv:
        from exact import exact
        with path.open('w') as f:
            for task in old():
                for cut in (3,7,14,24):
                    cert=exact(*cone(task,cut))
                    if cert:break
                else:
                    print('FAILED',task,flush=True)
                    continue
                print(task,cut,flush=True)
                f.write(json.dumps([task,cut,cert],separators=(',',':'))+'\n')
    records={tuple(k):(cut,v) for k,cut,v in map(json.loads,path.read_text().splitlines())}
    for task in old():
        cut,cert=records[task]
        verify(*cone(task,cut),cert)
    print('checked',len(list(old())))
