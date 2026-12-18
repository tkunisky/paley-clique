"""Exact specialization of lib_four_class_fit/local.py Star.build to sparse column inclusions."""
from fractions import Fraction as Q
import numpy as np

def scatter(d,index,K):
    assert len(set(index))==len(index) and min(index)>=0 and max(index)<d
    assert K.shape==(len(index),len(index))
    M=np.zeros((d,d),object)
    M[np.ix_(index,index)]=K
    return M

def source(W,R):
    i=np.flatnonzero(W.any(axis=1))
    x=W[i].astype(object)*Q(1,4)
    return scatter(len(W),i,x@R@x.T)

def build(g,powers,R,T,K,Z):
    v=np.concatenate([a.ravel() for a in powers]+[-t.ravel()*Q(1,12) for t in T])
    big=np.zeros((g.d,g.d),object)
    base=big.copy()
    for i,j,l,m in g.terms:
        big[i,j]+=v[l]*m
        if l<g.n**2*len(powers):base[i,j]+=v[l]*m
    base=(base+base.T)*Q(1,2)
    big=(big+big.T)*Q(1,2)
    children=[scatter(g.d,ix,K) for ix in g.edge]
    root=base+sum(children)-source(g.W,R)
    branch=base+sum(children[1:])-scatter(g.d,g.inv,K)
    axis=big+sum(children[2:])+scatter(g.d,g.edge[1],Z)-scatter(g.d,g.inv,Z)
    return axis,branch,root
