"""Rational replay of lib_outer_blocks using the whole-axis tests of lib_tree_axes."""
from pathlib import Path
import sys,json
base=Path(__file__).resolve().parent
sys.path.append(str(base.parent/'lib_signed_axis'))
from smalltree import Small
sys.path.insert(0,str(base.parent/'lib_tree_axes'))
from verify import Q,np,blocks,evaluate,bernstein,mix,pd,integers,Geometry

def check_tree(g,powers,R,T,K,Z):
    n=4
    assert K.shape==(g.p,g.p) and Z.shape==(g.h,g.h)
    for k in (2,3,4):
        D=g.restrict(k,mix(g.g.diag[k],powers))
        for i in range(k):
            rg=slice(n+i*g.p,n+(i+1)*g.p)
            D[rg,rg]+=K
        if k==3:
            D-=g.keep.T.astype(object)@K@g.keep.astype(object)
        if k==4:
            W=np.kron(np.array([[int(len(w)==0),Q(int(len(w)==1),4)] for w in g.g.nodes[4]],object),np.eye(n,dtype=object))
            V=W[g.rows[k]]
            assert np.array_equal(W,np.pad(V,((0,1),(0,0)))[g.groups[k]])
            D=D-V@R@V.T
        if k==2:
            D[:n,:n]-=T[0]/6
            links=[]
            for j,(hop,idx) in enumerate(zip(g.g.hops,g.past),1):
                off=g.restrict(2,mix(hop,powers))
                off[:n,:n]-=T[j]/12
                assert set(np.nonzero(off)[0])<=set(idx)
                links.append(off[idx])
            F=np.vstack(links)
            D=np.block([[D,F.T],[F,Z]])
            assert len(set(g.next))==g.h
            D[np.ix_(g.next,g.next)]-=Z
        print(('axis','branch','root')[k-2],D.shape,flush=True)
        assert pd(integers(D))

def check_outer(c,theta,R,H,obj):
    alpha,pen,a,beta=obj['pars']
    gamma=obj['gamma']
    eff=beta+4*gamma
    assert eff>=0 and pen>0 and alpha*pen>eff**2/128
    a0,b1,cap=obj['bounds']
    a0-=6*theta*c**3
    b1-=12*theta*c
    x,=obj['x']
    (u,v),=obj['L']
    coeff=np.array(obj['coeff'],object)
    degree=len(coeff)-1
    assert degree>=2 and coeff.shape==(degree+1,4,4)
    assert pd(integers(R)) and pd(integers(R-coeff[0]+coeff[2]/2))
    def sample(s,interior):
        V=evaluate(s,coeff)
        t=2*s
        D=t-c
        W=np.array([[1,0],[D,0],[c,0],[0,c]],object)
        k=a*(1-c*c+3*c*D)/4+x*(1-c*c)*D/2-alpha*D-c*D**2*pen
        k+=-a0-b1*c*D-(2*gamma-Q(3,4)*eff)*c*c*D
        cross=v*D-u+Q(3,4)*c*x*D
        I=W.T@(R-H)@W+np.array([[k+2*u*D,cross],[cross,-2*v-cap]])
        E=R[2:,2:]-H[2:,2:]-np.array([[a+beta*t,x],[x,Q(0)]])
        if interior:return np.block([[V,R@W],[W.T@R,I]])
        return np.block([[V,R[:,2:]],[R[2:,:],E]])
    for flag in (True,False):bernstein(lambda s:sample(s,flag),degree)

def signed(c,d,T,U,M,F,order,gamma):
    b,u=blocks(order)
    V=np.diag(u[1:],1)
    def chain(s):
        a,t=evaluate(s,d),evaluate(s,T)
        left=evaluate(s,F[:len(d)])
        right=evaluate(s,F[len(d):])
        def mat(z):
            f,g,x0,x1,x2,x3,w=left+z*right
            p=s*s+c*s+(1+c*c)/2
            r=f-c*w/2
            y=g+z*gamma+x2+s*x3-(s+c/2)*w
            B=np.zeros((12,12),object)
            B[:4,:4]=a+t-z*U
            B[4:,4:]=M
            B[0,0]+=2*((s+c)*y+p*w-x0-s*x1)
            row=[-r,-2*y,-4*w,f,g,x0,x1,x2,x3,w,w]
            B[0,1:]+=row
            B[1:,0]+=row
            return B
        D=mat(0)
        A=np.kron(np.diag(b),D)+np.kron(V+V.T,mat(1)-D)
        A[:4,:4]-=t
        return A
    bernstein(lambda s:evaluate(s,T),len(d)-1)
    bernstein(chain,len(d)+1)

def check(obj):
    c,m=obj['c'],obj['m']
    gamma=obj.get('gamma',Q(0))
    print('target',c,'degree',m,'gamma',float(gamma),flush=True)
    assert Q(1,2)<c<1 and obj['n']==4 and m>=4
    A,B,C,U,d,T,R,K,Z,M,F=[np.array(obj[k],object) for k in ('A','B','C','U','d','T','R','K','Z','M','F')]
    assert d.shape==T.shape==(m+1,4,4) and F.shape==(2*(m+1),7)
    for q in [A,B,C,U,R,K,Z,M,*d,*T]:assert np.all(q.T==q)
    assert M.shape==(8,8)
    if "plus" in sys.argv[2:]:from exactgram import coefs
    else:from gram import coefs
    blocks=coefs(c)
    dual=[M]+[np.array(x,object) for x in obj['dual']]
    assert len(dual)==len(blocks)
    charges=np.array([Q(0)]*len(blocks[0]))
    for w,v in zip(blocks,dual):
        assert w.shape[1:]==v.shape and all(isinstance(x,(int,Q)) for x in w.flat)
        if w.ndim==3:assert pd(integers(v))
        else:assert np.all(v>=0)
        charges+=w.reshape(len(w),-1)@v.ravel()
    alpha=obj['pars'][0]
    total=obj['pars'][3]+4*gamma
    charges[8]+=c*alpha
    charges[9]-=c*(alpha+total/4)
    delta=sum(4*abs(t) for t in charges[7:])
    print('rounding charge',float(delta),flush=True)
    charges[0]+=delta
    obj['bounds']=charges[:3]
    z,rr,j,l=charges[3:7]
    theta=(z+2*gamma)/6-total/8
    qr=-rr
    H=np.block([[A+U/3,B/2],[B/2,C-4*U/3]])
    e=np.eye(4,dtype=object)*Q(1)
    L=e[:,:2]
    pad=lambda z:L@z@L.T
    h=obj['penalty']
    a,b,cc=map(pad,(A,B,C))
    for v,w in [(0,2),(2,3)]:
        a+=h*np.outer(e[w],e[w])
        b-=h*(np.outer(e[v],e[w])+np.outer(e[w],e[v]))
        cc+=h*np.outer(e[v],e[v])
    powers=[a+cc/4-d[0],(b-d[1])/4,cc/16-d[2]/12]+[-x/12 for x in d[3:]]
    E=np.outer(e[0],e[0])
    powers[3]+=(c*j+qr)*E/12
    powers.extend([-theta*E/4,-j*E/48,-l*E/24,0*E])
    W=np.kron(np.eye(2,dtype=object),L)
    check_outer(c,theta,R,H,obj)
    signed(c,d,T,pad(U),M,F,obj['order'],gamma)
    check_tree(Small(m,4),powers,W@R@W.T,T,K,Z)
    print('PASS',c,flush=True)

if __name__=='__main__':
    assert __debug__
    if "fast" in sys.argv[2:]:
        sys.path.append(str(base.parent/"lib_interval_bounds"))
        import verify, fast
        verify.pd=fast.pd
    check(json.loads((base/sys.argv[1]).read_text(),parse_float=Q))
