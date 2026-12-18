import numpy as np
from fractions import Fraction as Q

def lift(s):
    E=np.eye(15,dtype=object if not isinstance(s,(float,np.floating)) else float)
    b=E[0]
    m,e,t,r,f,h,x,y,z=E[6:]
    return np.vstack([E[:6],m,e,b,s*b,e,s*e,t,r,f,h,x,y,z])

def links_matrix(c,u,e):
    return np.vstack([e[10],e[12],e[13]+c/2*e[6],e[16],e[17]-e[18]])

def rule(eta):
    if eta==0:v,a,b=Q(251,1000),Q(39,100),Q(5,2)
    else:
        assert eta==-Q(1,5) or eta==-.2
        v,a,b=Q(261,1000),Q(46,100),Q(16,5)
    return [v,(v-a*a)*(b*b-v)/v,a*a*b*b/v]
