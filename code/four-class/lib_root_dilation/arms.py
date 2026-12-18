from local import Star,alt
from itertools import permutations
import numpy as np
class Arms(Star):
    def __init__(self,m,n,r):
        super().__init__(m,n,r)
        assert m>=4
        from scipy.sparse import coo_matrix
        offset=len(self.sizes)
        self.sizes.extend([24]+[48]*(r-2))
        self.terms=[(x,y,j if j<offset*n*n else j+(r-1)*n*n,v) for x,y,j,v in self.terms]
        for a,b,d,e in permutations(range(4)):
            for j in range(2,r+1):
                self.terms.append((self.idx[alt(b,a,j),0],self.idx[(d,e),0],(offset+j-2)*n*n,1 if j==2 else 2))
        x,y,j,v=map(np.array,zip(*self.terms))
        self.map=coo_matrix((v,(x*self.d+y,j)),shape=(self.d**2,(len(self.sizes)+m+1)*n*n)).tocsr()
