"""Prefix an ordinary lib_mega10_replay four.py based replay by python3 ../lib_sparse_elimination/sparse.py."""
import ctypes as ct
import sys, subprocess, runpy, tempfile
from pathlib import Path
import numpy as np
assert __debug__
here=Path(__file__).resolve().parent
sys.path[0]=str(Path.cwd())
sys.path.extend(str(here.parent/p) for p in ['lib_tree_axes','lib_mega10_replay'])
import four

def sparse_test(mass,b):
    # For each nonzero mass entry, tensor only the corresponding 6x6 block.
    idx=[0,1,3,4]
    n=6*len(mass[0])
    assert mass.shape==(9,n//6,n//6) and 0<n<=256
    assert all(type(x) is int for x in mass.flat)
    assert (mass.transpose(0,2,1)==mass).all()
    assert type(b) is int
    k,i,j=np.nonzero(mass[idx])
    z=mass[idx][k,i,j].reshape(-1,1,1)
    def test(Y,g):
        assert Y.shape==(5,6,6) and g.shape==(4,4)
        assert all(type(x) is int for x in Y.flat) and all(type(x) is int for x in g.flat)
        X=np.zeros((n//6,n//6,6,6),object)
        np.add.at(X,(i,j),z*Y[k])
        X[0,0]-=b*Y[4]
        X[:,:,0,0]-=sum(g[a,c]*mass[p+q] for a,p in enumerate(idx) for c,q in enumerate(idx))
        X=X.transpose(0,2,1,3).reshape(n,n)
        assert np.array_equal(X,X.T)
        if min(X.diagonal())<=0:return False
        shifts=np.array([25-x.bit_length()//2 for x in X.diagonal()],np.int64)
        u,v=np.nonzero(X)
        s=shifts[u]+shifts[v]
        r=(X[u,v]<<s.clip(min=0))>>(-s).clip(min=0)
        if max(abs(r))>=2**53:return False
        A=np.zeros((n,n),np.int64)
        A[u,v]=r
        for gap in [25,32,38,41]:
            try:L=np.linalg.cholesky(A/2**50-np.eye(n)*2.**(-gap))
            except np.linalg.LinAlgError: continue
            W=np.ascontiguousarray(np.rint(L*2**48),dtype=np.int64)
            if certify(n,A,W)==1:return True
        return False
    return test

src=Path(four.__file__).read_text()
src=src.replace('    memo=set()', '    sparse=sparse_test(mass,b)\n    memo=set()')
src=src[:src.index('        idx=[0,1,3,4]')]+'''        if not sparse(Y,g):return False
'''+src[src.index('        memo.add(key)'):]
four.sparse_test=sparse_test
exec(src,four.__dict__)

with tempfile.TemporaryDirectory() as path:
    out=path+'/triangle.so'
    subprocess.run(['g++','-O3','-fPIC','-shared',str(here/'triangle.cpp'),'-o',out],check=True)
    certify=ct.CDLL(out).certify
    mat=np.ctypeslib.ndpointer(dtype=np.int64,ndim=2,flags='C_CONTIGUOUS')
    certify.argtypes=[ct.c_int,mat,mat]
    certify.restype=ct.c_int
    del sys.argv[0]
    print('lib_sparse_elimination sparse signed check',sys.argv,flush=True)
    runpy.run_path(sys.argv[0],run_name='__main__')
