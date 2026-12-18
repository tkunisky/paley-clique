"""Rational replay of c59525_square_columns four-column dissenting root using the whole-axis tests of lib_tree_axes."""
from pathlib import Path
import sys,json
base=Path(__file__).resolve().parent
sys.path.append(str(base.parent/'lib_signed_axis'))
sys.path.append(str(base.parent/'lib_outer_blocks'))
sys.path.append(str(base.parent/'lib_exchange_replay'))
for path in ('lib_vertex_cross','lib_four_class_fit','lib_four_class_replay','lib_projection_slots','lib_square_columns','lib_root_dilation','lib_extended_paths'):sys.path.append(str(base.parent/path))
from words import Small
sys.path.insert(0,str(base.parent/'lib_tree_axes'))
from verify import Q,np,blocks,evaluate,bernstein,mix,pd,integers,Geometry

def check_tree(g,powers,R,T,K,Z,rho):
    assert K.shape==Z.shape==(g.p,g.p)
    for V,G in zip((K,Z),g.groups):
        assert np.all(V==V.T)
        for p in G:assert np.array_equal(V[np.ix_(p,p)],V)
    sys.path.append(str(base.parent/"lib_fourth_moment_compare"))
    import direct
    D=direct.build(g,powers,R,T,K,Z)
    from words import source
    u=source(g,True)
    for name,H in zip(('axis','branch','root','second root'),[*D,D[2]+direct.source(g.W,R)-u@rho@u.T]):
        print(name,H.shape,flush=True)
        assert pd(integers(H))

def check_outer(c,theta,R,H,obj):
    alpha,pen,a,beta=obj['pars']
    gamma=obj['gamma']
    zeta,delta,xi,rho=[obj[k] for k in ('zeta','delta','xi','rho')]
    xi,rho=map(lambda a:np.array(a,object),(xi,rho))
    assert xi.shape==rho.shape==(4,4) and np.array_equal(xi,xi.T) and np.array_equal(rho,rho.T)
    ZV=np.zeros((4,4),object)
    ZV[0,:]=ZV[:,0]=[zeta,*obj['extraZ'],obj['second']]
    assert pd(integers(np.block([[xi,-ZV],[-ZV,3*rho]])))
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
    assert degree>=6 and coeff.shape==(degree+1,7,7)
    assert pd(integers(R)) and pd(integers(R-coeff[0]+coeff[2]/2))
    PP=np.array(obj["P"],object)
    assert PP.shape==(2,2,2) and np.array_equal(PP,PP.transpose(0,2,1))
    def sample(s,interior):
        V=evaluate(s,coeff)
        t=2*s
        P=PP[0]+t*PP[1]
        D=t-c
        f=np.array([1,D,t*t-1],object)
        e=np.eye(3,dtype=object)
        J=np.outer(e[0],e[0])
        W=np.vstack([np.outer(f,e[0]),c*e,[(1+3*c*c)/4,3*c/4,0]])
        Wd=W[:,1:].copy()
        Wd[-1,0]=-c/4
        k=a*(1-c*c+3*c*D)/4+(1-c*c)*(f[1:]@x)/2-alpha*D-c*D**2*pen
        k+=-3*zeta*c*c*D-a0-b1*c*D-(2*gamma-Q(3,4)*eff)*c*c*D
        Z=np.zeros((3,3),object)
        Z[0,1:]=Z[1:,0]=x
        G=(np.outer(f[1:],e[0])-e[1:]).T@L
        A=np.zeros((3,3),object)
        A[0,:]=A[:,0]=obj['lam'][:3]
        fee=np.array([[2*f[2]*(M[2,8]+c*M[3,8]+c*c*M[6,8]),0,0],[0,cap,M[0,8]],[0,M[0,8],M[8,8]]],object)
        I=W.T@(R-H)@W+k*J+G+G.T+Q(3,4)*c*D*Z-fee+c*f[2]*A
        E=R[3:,3:]-H[3:,3:]
        E[:3,:3]-=Z+(a+beta*t-2*delta*(t*t-1))*J
        added=np.array([t,t*t-1],object)@np.array(obj['exchange'],object)
        E[0,1:]+=added
        E[1:,0]+=added
        if interior==2:
            Y=R@Wd
            return np.block([[V,Y],[Y.T,I[1:,1:]-P-W[:,1:].T@(R-H)@W[:,1:]+Wd.T@(R-H)@Wd]])
        I[1:,1:]+=3*P
        if interior:return np.block([[V,R@W],[W.T@R,I]])
        return np.block([[V,R[:,3:]],[R[3:,:],E]])
    for flag in (True,False,2):bernstein(lambda s:sample(s,flag),degree)

def signed(c,d,T,U,M,F,order,gamma,sigma,lam,korder,delta,eta,slopeM,high,ext,P,exchange,second,extraZ):
    b,u=blocks(order)
    V=np.diag(u[1:],1)
    def chain(s):
        a,t=evaluate(s,d),evaluate(s,T)
        from path import row as links_matrix
        pol=[Q(1),s]
        while len(pol)<len(high)+4:pol.append(2*s*pol[-1]-pol[-2])
        a[0,0]-=np.array(pol[4:],object)@high
        more=np.array(pol[2:-1],object)@ext@links_matrix(c,None,np.eye(17,dtype=object))
        fd=len(F)//4
        left=evaluate(s,F[:fd])
        right=evaluate(s,F[fd:2*fd])
        last=evaluate(s,F[2*fd:3*fd])
        mixed=evaluate(s,F[3*fd:])
        def mat(z,k):
            x0=x1=x2=x3=0
            f,g,w,z2=left+z*right+k*last+z*k*mixed
            p=s*s+c*s+(1+c*c)/2
            r=f-c*w/2
            y=g+z*gamma+k*delta+x2+s*x3-(s+c/2)*w
            B=np.zeros((17,17),object)
            B[:5,:5]=a+t-z*U
            B[5:,5:]=M
            B[1,1]-=k*lam[3]
            B[1,2]+=Q(1,2)*((z-c*s)*lam[3]-k*lam[4])
            B[2,1]=B[1,2]
            B[2,2]+=(z-c*s)*lam[4]
            B[0,0]-=k*lam[0]
            B[0,1]-=k*lam[1]
            B[1,0]-=k*lam[1]
            B[0,2]-=k*lam[2]+s*z*sigma[2]
            B[2,0]-=k*lam[2]+s*z*sigma[2]
            B[0,0]-=s*z*sigma[0]
            B[0,1]-=s*z*sigma[1]
            B[1,0]-=s*z*sigma[1]
            B[0,0]+=2*((s+c)*y+p*w-x0-s*x1)
            row=[-r,-z2,-2*y,-4*w,f,g,x0,x1,x2,x3,w,w,z2,*(np.array([1,s,2*s*s-1,z],object)@eta)]
            B[0,1:]+=more[1:]
            B[1:,0]+=more[1:]
            B[0,1:]+=row
            B[1:,0]+=row
            from combine import lift
            L=lift(s)
            B[5,5]+=s*slopeM
            B[5,13]-=s*(M[5,8]+M[6,8])
            B[13,5]=B[5,13]
            B[np.ix_([5,13],[5,13])]-=3*(s*P[0]+(2*s*s-1)*P[1])/c
            add=np.array([(2*s*s-1+z)*Q(1,2),k],object)@exchange
            add[2]-=2*second*(z-2*s*s+1)
            B[0,6]-=Q(3,4)*c*add[2]
            B[6,0]=B[0,6]
            B[0,12]-=Q(3,2)*add[2]
            B[12,0]=B[0,12]
            add=add[:2]-Q(3,2)*(z-2*s*s+1)*extraZ
            B[0,1:3]+=(s+c)*add
            B[1:3,0]+=(s+c)*add
            B[3,1:3]-=2*add
            B[1:3,3]-=2*add
            return L.T@B@L
        D=mat(0,0)
        return np.array([D,mat(1,0)-D,mat(0,1)-D,mat(1,1)-mat(1,0)-mat(0,1)+D,np.pad(t,((0,8),(0,8)))])
    bernstein(lambda s:evaluate(s,T),len(d)-1)
    sys.path.insert(0,str(base.parent/"lib_bilinear_grid"))
    import grid as joint
    if "fast" in sys.argv[2:]:
        import fast
        joint.positive=fast.pd
    joint.test_all(chain,max(len(F)//4+1,len(high)+3,len(d)-1),M,lam,order,korder)

def check(obj):
    c,m=obj['c'],obj['m']
    gamma=obj.get('gamma',Q(0))
    print('target',c,'degree',m,'gamma',float(gamma),flush=True)
    assert Q(1,2)<c<1 and obj['n']==5 and m>=4
    A,B,C,U,d,T,R,K,Z,M,F=[np.array(obj[k],object) for k in ('A','B','C','U','d','T','R','K','Z','M','F')]
    assert d.shape==T.shape==(m+1,5,5) and F.shape==(4*(obj["fd"]+1),4)
    for q in [A,B,C,U,R,K,Z,M,*d,*T]:assert np.all(q.T==q)
    assert M.shape==(12,12)
    obj["matrix"]=M
    from path import coefs,dimensions
    sigma=obj["sigma"] if isinstance(obj["sigma"],list) else [obj["sigma"],Q(0)]
    extent=obj["extent"]
    off,na,nh=dimensions(extent)
    links,blocks,cross=coefs(c,extent)
    ext=np.array(obj["ext"],object)
    assert ext.shape==(extent-1,5)
    old=[*range(8),9,10,11]
    eta=np.array(obj["eta"],object)
    assert eta.shape==(4,3)
    dual=[M[np.ix_(old,old)]]+[np.array(x,object) for x in obj['dual']]
    assert len(dual)==len(blocks)
    charges=np.array([Q(0)]*len(blocks[0]))
    for w,v in zip(blocks,dual):
        assert w.shape[1:]==v.shape and all(isinstance(x,(int,Q)) for x in w.flat)
        if v is dual[0]:pass
        elif w.ndim==3:assert pd(integers(v))
        else:assert np.all(v>=0)
        charges+=w.reshape(len(w),-1)@v.ravel()
    charges+=cross.reshape(len(cross),-1)@ext.ravel()
    charges+=2*links.reshape(len(links),-1)@eta.ravel()
    alpha=obj['pars'][0]
    total=obj['pars'][3]+4*gamma+3*obj['zeta']
    sys.path.insert(0,str(base.parent/"lib_alternating_gram"))
    from sharp import plus as oldplus
    def plus(c,ids,L):return oldplus(c,ids,L)+2*L[0,6]*ids[21]+2*L[1,6]*ids[22]+2*L[3,6]*ids[25]+L[6,6]*c*c*(ids[7]-ids[48])
    Lext=np.array(obj['Lext'],object)
    assert Lext.shape==(7,7) and np.all(Lext==Lext.T)
    Lext[0,0]=c*obj['pars'][1]
    Lext[2,2]=2*alpha/c
    Lext[0,2]=Lext[2,0]=total/8
    Lext[0,5]=Lext[5,0]=Lext[3,4]=Lext[4,3]=0
    Lext[1,4]=Lext[4,1]=-Lext[2,3]
    Lext[[2,4,5],6]=Lext[6,[2,4,5]]=0
    assert pd(integers(Lext))
    charges+=plus(c,np.eye(len(charges),dtype=object),Lext)
    charges[8]+=c*(alpha+obj["slopeM"])
    charges[9]-=c*(alpha+total/4)
    delta=sum(4*abs(t) for t in charges[7:off])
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
    a,b,cc=map(pad,(A,B,C))
    L0,L1=-e[[3,4]],e[[0,3]]
    D0,D1=np.array(obj["D0"],object),np.array(obj["D1"],object)
    shift=obj["shift"]
    def both(Y):return Y+Y.T
    src=np.array(obj["source"],object)
    assert src.shape==(7,1)
    H=np.pad(H,((0,1),(0,1)))+both(src@np.eye(7,dtype=object)[6:])
    a+=both(e[:,[0,1,2,4]]@src[[0,1,2,6]]@e[4:])
    b+=both(e[:,:3]@src[3:6]@e[4:])
    a+=both(L0.T@D0)
    b+=both(L0.T@D1+L1.T@D0)+shift*(7*np.outer(e[0],e[0])-16*np.outer(e[3],e[3]))
    cc+=both(L1.T@D1)
    powers=[a+cc/4-d[0],(b-d[1])/4,cc/16-d[2]/12]+[-x/12 for x in d[3:]]
    E=np.outer(e[0],e[0])
    powers[3]+=((c*j+qr+sigma[0])*E+sum(sigma[i]*(np.outer(e[0],e[i])+np.outer(e[i],e[0])) for i in [1,2]))/12
    g=Small(m,5,extent)
    powers[3]+=shift*E/4
    powers.extend([(shift-theta)*E/4,-j*E/48,-l*E/24]+[-charges[-nh+i]*E/g.sizes[m+4+i] for i in range(nh)])
    powers.extend([-ext[i,2]*E/g.sizes[m+4+nh+i] for i in range(extent-1)])
    W=np.eye(10,dtype=object)[:,[0,1,2,5,6,7,4]]
    from words import adjust
    adjust(powers,g,np.array(obj["xi"],object),True)
    check_outer(c,theta,R,H,obj)
    signed(c,d,T,pad(U),M,F,obj['order'],gamma,sigma,obj['lam'],obj['korder'],obj['delta'],eta,obj['slopeM'],charges[off:off+na],ext,np.array(obj["P"],object),np.array(obj["exchange"],object),obj["second"],np.array(obj["extraZ"],object))
    check_tree(Small(m,5,extent),powers,W@R@W.T,T,K,Z,np.array(obj["rho"],object))
    print('PASS',c,flush=True)

if __name__=='__main__':
    assert __debug__
    if "fast" in sys.argv[2:]:
        sys.path.append(str(base.parent/"lib_interval_bounds"))
        import verify, fast
        pd=verify.pd=fast.pd
    check(json.loads((base/sys.argv[1]).read_text(),parse_float=Q))
