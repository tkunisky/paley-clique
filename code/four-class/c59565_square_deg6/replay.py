"""Rational replay of companion using the whole-axis tests of lib_tree_axes."""
from pathlib import Path
import sys,json
base=Path(__file__).resolve().parent
sys.path.append(str(base.parent/'lib_signed_axis'))
sys.path.append(str(base.parent/'lib_outer_blocks'))
sys.path.append(str(base.parent/'lib_exchange_replay'))
from smalltree import Small
sys.path.insert(0,str(base.parent/'lib_tree_axes'))
from verify import Q,np,blocks,evaluate,bernstein,mix,pd,integers,Geometry

def check_tree(g,powers,R,T,K,Z,rho):
    n=5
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
            vector=np.kron(np.array([Q(7,8) if not w else (-Q(1,32) if len(w)==2 else 0) for w in g.g.nodes[4]],object),np.array([1,0,0,0,0],object))
            u=vector[g.rows[k]]
            assert np.array_equal(vector,np.r_[u,0][g.groups[k]])
            assert pd(integers(D-rho*np.outer(u,u)))
            print('second root passed',D.shape,flush=True)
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
    zeta,delta,xi,rho=[obj[k] for k in ('zeta','delta','xi','rho')]
    aux=np.array(obj['aux'],object)
    assert rho>0 and aux.shape==(2,2) and pd(integers(aux))
    y=0
    test=np.array([[xi,-zeta,-y],[-zeta,3*rho-y,0],[-y,0,0]],object)
    test[1:,1:]+=aux
    test[:2,:2]-=aux
    assert pd(integers(test))
    eff=beta+4*gamma+3*zeta
    assert eff>=0 and pen>0 and alpha*pen>eff**2/128
    a0,b1,cap=obj['bounds']
    a0-=6*theta*c**3
    b1-=12*theta*c
    M=obj["matrix"]
    x=np.array(obj['x'],object)
    L=np.array(obj['L'],object)
    coeff=np.array(obj['coeff'],object)
    degree=len(coeff)-1
    assert degree>=4 and coeff.shape==(degree+1,6,6)
    assert pd(integers(R)) and pd(integers(R-coeff[0]+coeff[2]/2))
    def sample(s,interior):
        V=evaluate(s,coeff)
        t=2*s
        D=t-c
        f=np.array([1,D,t*t-1],object)
        e=np.eye(3,dtype=object)
        J=np.outer(e[0],e[0])
        W=np.vstack([np.outer(f,e[0]),c*e])
        k=a*(1-c*c+3*c*D)/4+(1-c*c)*(f[1:]@x)/2-alpha*D-c*D**2*pen
        k+=-3*zeta*c*c*D-Q(3,4)*xi*(1-c*c-c*D)-a0-b1*c*D-(2*gamma-Q(3,4)*eff)*c*c*D
        Z=np.zeros((3,3),object)
        Z[0,1:]=Z[1:,0]=x
        G=(np.outer(f[1:],e[0])-e[1:]).T@L
        A=np.zeros((3,3),object)
        A[0,:]=A[:,0]=obj['lam']
        fee=np.array([[2*f[2]*(M[2,8]+c*M[3,8]+c*c*M[6,8]),0,0],[0,cap,M[0,8]],[0,M[0,8],M[8,8]]],object)
        I=W.T@(R-H)@W+k*J+G+G.T+Q(3,4)*c*D*Z-fee+c*f[2]*A
        E=R[3:,3:]-H[3:,3:]-Z-(a+beta*t-2*delta*(t*t-1))*J
        if interior:return np.block([[V,R@W],[W.T@R,I]])
        return np.block([[V,R[:,3:]],[R[3:,:],E]])
    for flag in (True,False):bernstein(lambda s:sample(s,flag),degree)

def signed(c,d,T,U,M,F,order,gamma,sigma,lam,korder,delta):
    b,u=blocks(order)
    V=np.diag(u[1:],1)
    def chain(s):
        a,t=evaluate(s,d),evaluate(s,T)
        left=evaluate(s,F[:len(d)])
        right=evaluate(s,F[len(d):2*len(d)])
        last=evaluate(s,F[2*len(d):])
        def mat(z,k):
            f,g,x0,x1,x2,x3,w,z2=left+z*right+k*last
            p=s*s+c*s+(1+c*c)/2
            r=f-c*w/2
            y=g+z*gamma+k*delta+x2+s*x3-(s+c/2)*w
            B=np.zeros((14,14),object)
            B[:5,:5]=a+t-z*U
            B[5:,5:]=M
            B[0,0]-=k*lam[0]
            B[0,1]-=k*lam[1]
            B[1,0]-=k*lam[1]
            B[0,2]-=k*lam[2]+s*z*sigma[2]
            B[2,0]-=k*lam[2]+s*z*sigma[2]
            B[0,0]-=s*z*sigma[0]
            B[0,1]-=s*z*sigma[1]
            B[1,0]-=s*z*sigma[1]
            B[0,0]+=2*((s+c)*y+p*w-x0-s*x1)
            row=[-r,-z2,-2*y,-4*w,f,g,x0,x1,x2,x3,w,w,z2]
            B[0,1:]+=row
            B[1:,0]+=row
            return B
        D=mat(0,0)
        return np.array([D,mat(1,0)-D,mat(0,1)-D,np.pad(t,((0,9),(0,9)))])
    bernstein(lambda s:evaluate(s,T),len(d)-1)
    if "compact" in sys.argv[2:]:
        sys.path.append(str(base.parent/"lib_four_class_replay"))
        import compact as joint
    else:import skewjoint as joint
    if "fast" in sys.argv[2:]:
        import fast
        joint.positive=fast.pd
    joint.test_all(chain,len(d)+1,M,lam,order,korder)

def check(obj):
    c,m=obj['c'],obj['m']
    gamma=obj.get('gamma',Q(0))
    print('target',c,'degree',m,'gamma',float(gamma),flush=True)
    assert Q(1,2)<c<1 and obj['n']==5 and m>=4
    A,B,C,U,d,T,R,K,Z,M,F=[np.array(obj[k],object) for k in ('A','B','C','U','d','T','R','K','Z','M','F')]
    assert d.shape==T.shape==(m+1,5,5) and F.shape==(3*(m+1),8)
    for q in [A,B,C,U,R,K,Z,M,*d,*T]:assert np.all(q.T==q)
    assert M.shape==(9,9)
    M[5,8]=M[8,5]=-M[6,8]
    obj["matrix"]=M
    assert pd(integers(M))
    from exactgram import coefs
    sigma=obj["sigma"] if isinstance(obj["sigma"],list) else [obj["sigma"],Q(0)]
    blocks=coefs(c)
    dual=[M[:8,:8]]+[np.array(x,object) for x in obj['dual']]
    assert len(dual)==len(blocks)
    charges=np.array([Q(0)]*len(blocks[0]))
    for w,v in zip(blocks,dual):
        assert w.shape[1:]==v.shape and all(isinstance(x,(int,Q)) for x in w.flat)
        if w.ndim==3:assert pd(integers(v))
        else:assert np.all(v>=0)
        charges+=w.reshape(len(w),-1)@v.ravel()
    alpha=obj['pars'][0]
    total=obj['pars'][3]+4*gamma+3*obj['zeta']
    sys.path.insert(0,str(base.parent/"lib_alternating_gram"))
    from cost import plus
    Lext=np.array(obj['Lext'],object)
    assert Lext.shape==(6,6) and np.all(Lext==Lext.T)
    Lext[0,0]=c*obj['pars'][1]
    Lext[2,2]=2*alpha/c
    Lext[0,2]=Lext[2,0]=total/8
    Lext[0,5]=Lext[5,0]=Lext[3,4]=Lext[4,3]=0
    Lext[1,4]=Lext[4,1]=-Lext[2,3]
    assert pd(integers(Lext))
    charges+=plus(c,np.eye(len(charges),dtype=object),Lext)
    charges[8]+=c*alpha
    charges[9]-=c*(alpha+total/4)
    delta=sum(4*abs(t) for t in charges[7:])
    print('rounding charge',float(delta),flush=True)
    charges[0]+=delta
    obj['bounds']=charges[:3]
    z,rr,j,l=charges[3:7]
    theta=(z+2*gamma)/6+obj['zeta']/2-total/8
    qr=-rr
    H=np.block([[A+U/3,B/2],[B/2,C-4*U/3]])
    e=np.eye(5,dtype=object)*Q(1)
    L=e[:,:3]
    pad=lambda z:L@z@L.T
    h=obj['penalty']
    a,b,cc=map(pad,(A,B,C))
    for v,w in [(0,3),(3,4)]:
        a+=h*np.outer(e[w],e[w])
        b-=h*(np.outer(e[v],e[w])+np.outer(e[w],e[v]))
        cc+=h*np.outer(e[v],e[v])
    powers=[a+cc/4-d[0],(b-d[1])/4,cc/16-d[2]/12]+[-x/12 for x in d[3:]]
    E=np.outer(e[0],e[0])
    powers[3]+=((c*j+qr+sigma[0])*E+sum(sigma[i]*(np.outer(e[0],e[i])+np.outer(e[i],e[0])) for i in [1,2]))/12
    powers.extend([-theta*E/4,-j*E/48,-l*E/24,0*E])
    W=np.kron(np.eye(2,dtype=object),L)
    check_outer(c,theta,R,H,obj)
    signed(c,d,T,pad(U),M,F,obj['order'],gamma,sigma,obj['lam'],obj['korder'],obj['delta'])
    check_tree(Small(m,5),powers,W@R@W.T,T,K,Z,obj['rho'])
    print('PASS',c,flush=True)

if __name__=='__main__':
    assert __debug__
    if "fast" in sys.argv[2:]:
        sys.path.append(str(base.parent/"lib_interval_bounds"))
        import verify, fast
        verify.pd=fast.pd
    check(json.loads((base/sys.argv[1]).read_text(),parse_float=Q))
