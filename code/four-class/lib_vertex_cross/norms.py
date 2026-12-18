"""Moment templates. The first seven slots directly change the pencil."""
import numpy as np
names='one H M3 Z r Jm L M1 M2 H6 Z0 T0 J0 L0 w33 w34 w44 l33 l34 l44 rr p wt'.split()

def matrices(c,v):
    one,H,m3,z,r,j,l,m1,m2,h6,z0,t0,j0,l0,w33,w34,w44,l33,l34,l44,rr,p,wt=v
    l34=c*z+l33
    l44=c*c*H+2*c*z+l33
    u=np.array([0,0,0,1,1],object)
    b=np.array([1,c,0,0,c*c],object)
    def interior(m):
        return one*np.outer(b,b)+H*(np.outer(b,u)+np.outer(u,b))+c*c*m*np.outer(u,u)
    def initial(h,z,a,j,l):
        return np.array([[one,c*one,0,H,c*c*one+H],
                         [c*one,one,H,0,r],
                         [0*one,H,h,z,a],
                         [H,0,z,h,j],
                         [c*c*one+H,r,a,j,l]],object)
    G=initial(H,z,c*H+z,j,l)
    V=initial(h6,z0,t0,j0,l0)
    A=G-interior(m2)
    D=V-interior(m1)
    # T = E <Y_i,s_i f Y_i>, L = Gram(E s_i Y_i), exterior only
    T=A*0
    T[1,:]=T[:,1]=A[2]
    T[2,:]=T[:,2]=D[2]
    T[3:,3:]=[[w33,w34],[w34,w44]]
    L=A*0
    L[1,:]=L[:,1]=A[2]
    L[2,:]=L[:,2]=A[2]
    L[3:,3:]=[[l33,l34],[l34,l44]]
    E=(A+D+T+L)/4
    B=E+interior((m2+m1)/2)
    q=(T[3]+T[4]-c*D[2])/4
    P=np.zeros((7,7),object)
    # b_m, b, s b, e, s e, T', r*
    P[1:6,1:6]=B
    P[0,0]=m3
    P[0,1:6]=P[1:6,0]=[H/c,H,0,c*m2,c*(H+m2)]
    P[1:6,6]=P[6,1:6]=q
    P[6,6]=rr
    ix=[0,3,1,2,3,4,5,6]
    W=P[np.ix_(ix,ix)]
    def row(a,x,d):
        v=np.pad(a,((0,1),(0,1)))
        v[-1,:-1]=v[:-1,-1]=x
        v[-1,-1]=d
        return v
    anti=row((A-D-T+L)[2:,2:],(T[3]-T[4]+c*D[2])[2:]/2,p/4-rr)
    third=row(A[1:,1:],T[3,1:],wt)
    fourth=row(A[1:,1:],(T[4]-c*T[2])[1:],m2)
    return [W,D[1:,1:],(A-D)[2:,2:],(A+D-T-L)[np.ix_([1,3,4],[1,3,4])],
            (A-D+T-L)[3:,3:],anti,third,fourth,
            L[np.ix_([1,3],[1,3])],(A-L)[np.ix_([1,3,4],[1,3,4])],
            P[np.ix_([2,3,4,5,6],[2,3,4,5,6])]-np.pad(interior((m2+m1)/2)[1:,1:],((0,1),(0,1))),
            np.array([[one,H/c],[H/c,m1]],object),
            np.array([m3-2*m2+m1,m2-m1,h6-c*c*m1,H-h6,H/2-rr],object)]

def coefs(c):
    eye=np.eye(len(names),dtype=object)*c/c
    return [np.array(z,object) for z in zip(*(matrices(c,v) for v in eye))]
