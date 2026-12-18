"""Extra costs on top of the base exterior Gram for the 6 by 6 exterior Gram."""
def plus(c,ids,L):
    one,H,M3,Z,r,J,l,M1,M2,H6,Z0,T0=ids[:12]
    a=1-c*c
    return (2*L[0,1]*M3 + L[1,1]*M2 + 2*(L[1,2]+L[0,4])*(T0-c*H6)
            + 2*L[0,3]*M2 + 2*L[1,3]*M1 + L[2,4]*(a*H6+c*c*M1)
            + L[3,3]*M1+L[4,4]*(a*H6+c*c*M1)/2
            + 2*L[1,5]*Z + 2*L[2,5]*a*H + 2*L[3,5]*Z0
            + 2*L[4,5]*a*H + L[5,5]*(a*a)*one)
