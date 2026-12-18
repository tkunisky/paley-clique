from norms import matrices,names
import numpy as np
def plus(c,v):
    blocks=matrices(c,v[:len(names)])
    one,H,m3,z,r,j,l,m1,m2,h6,z0,t0,j0,l0=v[:14]
    f50,a,b,d,e,f,h,alt,f5,p,q,t,u,w=v[len(names):]
    F=c*c*one+H
    J=c*r+j
    D=c**3*one+2*c*H
    G=np.array([[one,c*one,F,r],[c*one,F,D+z,J],[F,D+z,l,q],[r,J,q,u]],object)
    B=np.array([[c*one,F,r,alt],[F,D+z,J,p],[r,J,f5,t],[alt,p,t,w]],object)
    A=np.array([[one,c*one,F,r],[c*one,c*c*one+h6,c*F+t0,a],[F,c*F+t0,l0,b],[r,a,b,d]],object)
    V=np.array([[c*one,F,r,alt],[F,D+z0,c*r+j0,e],[r,c*r+j0,f50,f],[alt,e,f,h]],object)
    for s in (1,-1):
        blocks.insert(-1,A+s*V)
        blocks.insert(-1,(G-A+s*(B-V))[1:,1:])
    blocks.insert(-1,np.array([[one,H/c],[H/c,m3-3*m2+3*m1]],object))
    return blocks
def coefs(c):
    return [np.array(z,object) for z in zip(*(plus(c,v) for v in np.eye(len(names)+14,dtype=object)*c/c))]
