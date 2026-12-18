#include <cstdint>
// Certify by symmetric diagonal dominance as in 0573, using triangular W.
using wide = __int128_t;
extern "C" int certify(int n, const int64_t *A, const int64_t *W) {
    if(n <= 0 || n > 256) return 0;
    wide row[256];
    const wide unit = wide(1)<<46;
    for(int i=0;i<n;i++){
        row[i]=-n*unit;
        for(int j=0;j<n;j++){
            int64_t a=A[i*n+j], w=W[i*n+j];
            if(a!=A[j*n+i] || a<=-(1LL<<53) || a>=(1LL<<53)) return 0;
            if((j>i && w!=0) || w<=-(1LL<<50) || w>=(1LL<<50)) return 0;
        }
    }
    for(int i=0;i<n;i++) for(int j=0;j<=i;j++){
        wide x=wide(A[i*n+j])*unit;
        for(int k=0;k<=j;k++) x-=wide(W[i*n+k])*W[j*n+k];
        if(i==j) row[i]+=x;
        else{
            if(x>0) x=-x;
            row[i]+=x;
            row[j]+=x;
        }
    }
    for(int i=0;i<n;i++) if(row[i]<=0) return 0;
    return 1;
}
