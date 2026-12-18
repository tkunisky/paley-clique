"""Recover an exact separating hyperplane on the active face of a numerical LP."""
from cones import *
def exact(rows,keys):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.linalg import qr
    from sympy import Matrix
    A=np.array([[r.get(k,0) for k in keys] for r in rows],int)
    B=np.array([int(k[0]=='!') for k in keys])
    dual=linprog(np.zeros(len(keys)),A_ub=-A,b_ub=np.zeros(len(rows)),A_eq=[B],b_eq=[-1],bounds=(None,None))
    if not dual.success:return
    ix=np.flatnonzero(dual.x)
    active=A[abs(A@dual.x)<1.e-7][:,ix]
    piv=qr(active.T,mode='economic',pivoting=True)[2]
    C=np.vstack([B[ix],active[piv[:len(ix)-1]]])
    try:
        ans=Matrix(C.tolist()).inv(method='DM')[:,0]
    except ValueError:return
    den=math.lcm(*(int(x.q) for x in ans))
    cert=[[keys[i],-int(x*den)] for i,x in zip(ix,ans) if x]
    try:verify(rows,keys,cert)
    except AssertionError:return
    return cert

if __name__=='__main__':
    letters=sys.argv[1]
    path=base/('proof-'+letters+'.jsonl')
    done=Counter()
    with path.open('w') as f:
        for task in tasks(letters):
            for cut in (3,7,14,24):
                rows,keys=cone(task,cut)
                cert=exact(rows,keys)
                if cert:break
            else:
                print('FAILED',task,flush=True)
                continue
            f.write(json.dumps([task,cut,cert],separators=(',',':'))+'\n')
            done[task[0],cut]+=1
            if sum(done.values())%50==0:print('verified',sum(done.values()),done,flush=True)
    print('totals',done,'expected',len(list(tasks(letters))))
    assert len(list(tasks(letters)))==sum(done.values())
