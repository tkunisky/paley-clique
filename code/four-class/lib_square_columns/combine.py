import numpy as np

def lift(s):
    E=np.eye(13,dtype=object if not isinstance(s,(float,np.floating)) else float)
    b=E[0]
    m,e,t,r,f,x,y,z=E[5:]
    return np.vstack([E[:5],m,e,b,s*b,e,s*e,t,r,f,x,y,z])
