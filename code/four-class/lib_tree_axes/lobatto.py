"""Gauss-Lobatto on h=(s1+s2)/2 for two independent standard semicircles."""
from fractions import Fraction as Q
from math import comb

def catalan(i):
    return comb(2*i,i)//(i+1)

def moment(i):
    if i%2:return Q(0)
    return Q(sum(comb(i,j)*catalan(j//2)*catalan((i-j)//2)
                 for j in range(0,i+1,2)),2**i)

def jacobi(n):
    """Returns r[0]=0 and r[j] = squared off-diagonal at (j-1,j), 1<=j<n."""
    assert n>=2
    mom=[moment(i) for i in range(2*n)]
    def norm(p):
        return sum(x*y*mom[i+j] for i,x in enumerate(p) for j,y in enumerate(p))
    p=[Q(1)]
    prev=[]
    h=Q(1)
    r=[Q(0)]
    pivot=Q(2)
    for j in range(1,n-1):
        y=[Q(0)]+p
        for i,z in enumerate(prev):y[i]-=r[-1]*z
        a=norm(y)
        r.append(a/h)
        pivot=2-r[-1]/pivot
        assert pivot>0 and r[-1]>0
        prev,p,h=p,y,a
    return r+[2*pivot]

def blocks(n):
    """Returns diagonal coefficients b and adjacent coefficients u in a scaled basis.
    The LMI diagonal is b[i]*(T+d) minus T at i=0, off-diagonal -u[i]*C at (i-1,i).
    """
    r=jacobi(n)
    b=[Q(1)]
    u=[Q(0)]
    for j in range(1,n):
        b.append(b[-1]*r[j])
        u.append(b[-1])
    return b,u

def check(n):
    r=jacobi(n)
    y=[Q(1)]+[Q(0)]*(n-1)
    for k in range(2*n-2):
        assert y[0]==moment(k)
        y=[(y[j-1] if j else 0)+(r[j+1]*y[j+1] if j+1<n else 0)
           for j in range(n)]
    print(n,'last squared edge',r[-1],'matches through',2*n-3)

if __name__=='__main__':
    for size in (2,3,4,6,8,10,12,16,20):check(size)
