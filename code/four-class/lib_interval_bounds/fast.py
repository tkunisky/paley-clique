"""Sufficient rational positive-definiteness check for a symmetric integer matrix."""
import numpy as np

def pd(M):
    n=len(M)
    assert M.shape==(n,n) and n<=1024 and M.dtype==object and np.all(M.T==M)
    # As in lib_tree_axes/verify.py, M must have Python integer entries.
    assert all(type(x) is int for x in M.flat)
    if min(M.diagonal())<=0:return False
    ex=np.array([int(x).bit_length()//2 for x in M.diagonal()])
    shift=48-ex[:,None]-ex[None,:]
    A=np.right_shift(np.left_shift(M,np.maximum(shift,0)),np.maximum(-shift,0))
    if np.abs(A).max()>=2**50:return False
    A=A.astype(np.int64)
    # Floating point only suggests an integer factor.
    for gap in (2**24,2**17,2**12):
        try:
            L=np.linalg.cholesky((A-gap*np.eye(n))/2**48)
        except np.linalg.LinAlgError:
            continue
        if not np.all(np.abs(L)<2):return False
        W=np.rint(L*2**48).astype(np.int64)
        if not np.all(np.abs(W)<=2**49):return False
        h=W>>32
        m=(W>>16)&65535
        l=W&65535
        # Round the last three coefficients down separately.
        def both(X):
            return X+X.T
        D=A-((h@h.T)<<16)-both(h@m.T)
        D-= (both(h@l.T)+m@m.T)>>16
        D-= both(m@l.T)>>32
        D-= (l@l.T)>>48
        if np.max(np.abs(D))>=2**51:return False
        if np.all(2*np.diag(D)>np.abs(D).sum(axis=0)+4*n):return True
    return False

if __name__=='__main__':
    from time import perf_counter
    rng=np.random.default_rng(47)
    for n in (3,8,40,120,231):
        G=rng.integers(-100,100,size=(n,n+4)).astype(object)
        A=G@G.T
        for s in (0,60,300):
            X=A*(1<<s)
            start=perf_counter()
            assert pd(X)
            elapsed=perf_counter()-start
            X[0]=X[1]
            X[:,0]=X[:,1]
            assert not pd(X)
            X[0,0]-=1
            assert not pd(X)
            print(n,s,elapsed,flush=True)
