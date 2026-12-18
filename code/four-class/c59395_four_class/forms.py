"""Extra charges in the ordering of lib_projection_slots/projection.py, extended by lib_extended_paths/path.py."""
import numpy as np

def terms(c, ids, lo, hi):
    one,H,_,z,_,_,_,m1,m2,h6,z0,t0,j0,l0=ids[:14]
    a=1-c*c
    # Upper bound on H^2/c^2. With hi=0 use Jensen instead.
    b=((hi+lo)*H-lo*hi*one)/(c*c) if hi else m1
    h8=ids[55]
    u,v,w=ids[25:28]
    r,t=ids[36:38]
    d=t0-c*h6
    # Gram matrices of the four columns W, a, v, F of lib_projection_slots.
    C=np.array([[a*one,-c*H,ids[4]-c**3*one-2*c*H,H],
                [-c*H,h6-c*c*m1,j0-c**2*H-c*c*m1-c*z0,z0],
                [ids[4]-c**3*one-2*c*H,j0-c**2*H-c*c*m1-c*z0,l0-c**4*one-2*c*c*H-c*c*m1-2*c*t0+c*c*h6,d],
                [H,z0,d,h6]])
    D=np.array([[H,z0,d,h6],[z0,u,v,r],[d,v,w,t],[h6,r,t,h8]])
    K=np.array([[m2-ids[34],m1-ids[46]],[m1-ids[46],b-ids[48]]])-c*c/a*np.array([[ids[28],ids[30]],[ids[30],ids[38]]])
    return b,[D,C-D,K]

def increment(c, ids, b, L):
    return (L[3,3]+c*c*(L[4,4]/2+L[6,6]))*(b-ids[7])
