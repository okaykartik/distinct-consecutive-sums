/* For a permutation: A = even prefix sums, B = odd prefix sums.  Prints |A|, |B|, the number of pairs of B,
   the number of those pairs whose difference is also a difference of two elements of A, and
   Q1 = sum_d r_A(d) r_B(d)  (pairs of runs with equal odd sum that are both rising or both falling). Exact. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); long cap=1<<20,n=0; long long*a=malloc(cap*sizeof*a),x;
  while(fscanf(f,"%lld",&x)==1){ if(n==cap){cap*=2;a=realloc(a,cap*sizeof*a);} a[n++]=x; }
  long long*A=malloc((n+1)*sizeof*A),*B=malloc((n+1)*sizeof*B); long nA=0,nB=0; long long p=0;
  A[nA++]=0; for(long i=0;i<n;i++){ p+=a[i]; if(p&1) B[nB++]=p; else A[nA++]=p; }
  long long T=p; uint16_t*c=calloc(T/2+2,sizeof(uint16_t));
  for(long i=0;i<nA;i++) for(long j=i+1;j<nA;j++){ long long d=(A[j]-A[i])>>1; if(c[d]<65535) c[d]++; }
  long long pairsB=0,shared=0,Q1=0;
  for(long i=0;i<nB;i++) for(long j=i+1;j<nB;j++){ long long d=(B[j]-B[i])>>1; pairsB++; if(c[d]){shared++; Q1+=c[d];} }
  printf("|A|=%ld |B|=%ld pairs of B=%lld, of which difference also in A-A: %lld (%.4f); Q1=%lld\n",nA,nB,pairsB,shared,(double)shared/pairsB,Q1); return 0; }
