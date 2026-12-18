"""Five contrast sources, indexed 0 through 4. The last uses two letters on input zero."""
import numpy as np
from fractions import Fraction as Q
from scipy.sparse import coo_matrix
from arms import Arms

class Small(Arms):
    def __init__(self,m,n,r):
        super().__init__(m,n,r)
        assert self.patterns[0]==(1,1,1)
        # Add the mixed entries on the same words used by the old [123] slot.
        pairs={i:(w,h) for (w,h),i in self.idx.items()}
        k=(m+1)*n*n
        rows=[]
        for i,j,l,t in self.terms:
            if l!=k:continue
            x,u=pairs[i]
            y,v=pairs[j]
            assert u==v==0 and len(x)==1 and len(y)==2 and len(set(x+y))==3 and t==1
            for d in (1,2,3):
                rows.extend([(i,self.idx[y,d],k+d,t),(self.idx[x,d],j,k+d*n,t)])
        assert len(rows)==144
        self.terms+=rows
        i,j,z,t=map(np.array,zip(*rows))
        self.map+=coo_matrix((t,(i*self.d+j,z)),shape=self.map.shape).tocsr()

def source(g,exact=False):
    out=np.zeros((g.d,5),object if exact else float)
    for (w,i),pos in g.idx.items():
        if i<4 and len(w)==1:out[pos,i]=int(w[0]==0)-Q(1,4)
        if i==0 and len(w)==2:out[pos,4]=Q(int(0 in w),2)-Q(1,4)
    return out

def adjust(powers,g,Xi,exact=False):
    E=np.eye(g.n,dtype=object if exact else float)
    u=E[:4]
    w=E[:1]
    X=u.T@Xi[:4,:4]@u
    Y=u.T@Xi[:4,4:5]@w
    Y=Y+Y.T
    Z=w.T@Xi[4:,4:]@w
    i=g.m+1
    j=i+len(g.patterns)
    powers[0]=powers[0]-3*(X+Z)/4
    powers[2]=powers[2]+X/16
    powers[1]=powers[1]-3*Y/16
    powers[3]=powers[3]-Y/16
    powers[i]=powers[i]+Y/16
    powers[4]=powers[4]-Z/16
    powers[j]=powers[j]+Z/16
