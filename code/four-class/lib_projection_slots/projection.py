import numpy as np
from long import plus
from norms import names,matrices
def forms(c,v,order=2):
    old=v[:len(names)]
    one,H,m3,z,r,j,l,m1,m2,h6,z0,t0,j0,l0,w33,w34,w44,l33=old[:18]
    small=plus(c,np.r_[old,v[-14:]])
    it=iter(v[len(names):-14])
    alt=v[-7]
    rr,p,wt=old[20:23]
    def sym(n):
        a=np.zeros((n,n),object)
        for i in range(n):
            for j in range(i,n):
                a[i,j]=a[j,i]=next(it)
        return a
    parts=matrices(c,old)
    D=parts[1]
    A=D.copy()
    A[1:,1:]+=parts[2]
    q=np.array([[1,0,0],[0,0,-c],[0,1,0],[0,0,1]],object)
    Y=[q.T@D@q]
    L=[l33]
    swap=[np.array([z,next(it),next(it)],object)]
    XX=[(q.T@A@q)[1:,1:],np.array([[w33,w34-c*z0],[w34-c*z0,w44-2*c*t0+c*c*h6]],object)]
    for k in range(1,order+1):
        if k==1:
            m=np.zeros((3,3),object)
            m[0,:]=m[:,0]=[H,z0,t0-c*h6]
            m[1:,1:]=sym(2)
        elif k==2:
            m=sym(3)
            m[0,0]=h6
        else:m=sym(3)
        Y.append(m)
        L.append(next(it))
        swap.append(np.array([next(it) for _ in range(3)],object))
        if k>1:XX.append(sym(2))
        XX.append(sym(2))
    assert order==2
    # Use the third-row squared norm from the common matrix.
    XX[2][0,0]=wt
    def mat(i):
        k=i//2
        a=(i+1)//2
        R=np.zeros((6,6),object)
        R[:3,:3]=Y[a]
        R[3,3]=L[a]
        R[3,:3]=R[:3,3]=swap[k]
        R[4:,4:]=XX[i]
        if i%2:
            R[4:,:3]=np.tile(swap[k],(2,1))
            R[4:,3]=swap[k][1:]
        else:
            R[4:,:3]=Y[k][1:]
            R[4:,3]=L[k]
        R[:4,4:]=R[4:,:4].T
        return R
    M=[mat(i) for i in range(2*order+1)]
    a=(1-c*c)*one-c*c*m3
    diff=alt-2*c*r+c*c*(c*c*one+H)-c*c*m3
    S=[(a+diff)/2,next(it),4*rr,next(it),next(it)]
    O=[(a-diff)/2,p-4*rr,next(it)]
    H8=next(it)
    assert next(it,None) is None
    # Rows F, a, b against W,F,a,b and f g.
    inner=np.array([[H,h6,z0,t0-c*h6],[Y[0][1,0],z0,Y[0][1,1],Y[0][1,2]],
                    [Y[0][2,0],t0-c*h6,Y[0][2,1],Y[0][2,2]]],object)
    w,f,u,vv=inner.T
    fg=np.array([swap[1][0],swap[0][1],swap[0][2]],object)
    zero=w*0
    crosses=np.array([zero,f,zero,(w+f)/2,f,(u+fg)/2,(vv+fg)/2+c*f,fg/2],object)
    weighted=Y[1].copy()
    weighted[0,:]=weighted[:,0]=Y[2][0]
    weighted[0,0]=H8
    joint=(inner[:,1:]+weighted)/2
    small[0]=np.block([[small[0],crosses],[crosses.T,joint]])
    signed=np.array([zero,(w+f)/2,(c*w+u+vv+c*f)/2,vv+c*f],object)
    def hankel(u):
        n=len(u)//2+1
        return np.array([u[i:i+n] for i in range(n)],object)
    def project(X,sign):
        return X[-2,-2]+X[-1,-1]+2*sign*X[-1,-2]
    same=[]
    for i in range(3):
        k=i//2
        average=2*sum(swap[k][1:]) if i%2 else project(Y[k],1)/2+2*L[k]
        same.append(S[i]+2*S[i+1]+S[i+2]-project(XX[i]+XX[i+1],1)+average)
    mixed=[O[k]-O[k+1]-project(XX[2*k]+XX[2*k+1],-1)+project(Y[k],-1)/2 for k in range(2)]
    blocks=[np.block([[M[i+j] for i in range(order+1)]for j in range(order+1)]),
            np.block([[M[i+j]-M[i+j+2] for i in range(order)] for j in range(order)]),
            hankel(S),hankel([S[i]-S[i+2] for i in range(3)]),hankel(O),hankel(same),
            np.array([[(5*one/6-c*c*one-H),-c*H-z],[-c*H-z,5*H/6-c*c*m1-l33]],object)]
    return signed,small[:-1]+blocks+[np.r_[small[-1],np.array([m2-XX[2][1,1],O[1]-O[2],same[0]-same[2],mixed[1],mixed[0]-mixed[1]],object)]]

def coefs(c):
    eye=np.eye(len(names)+28+5+14,dtype=object)*c/c
    signed,allforms=zip(*(forms(c,v) for v in eye))
    values=[np.array(z,object) for z in zip(*allforms)]
    # One more scalar H6-H8.
    values[-1]=np.column_stack([values[-1],eye[:,9]-eye[:,-15]])
    return np.array(signed,object),values
