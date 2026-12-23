/* For a permutation (one integer per line): histogram of r(s) = number of runs with sum s, over odd s.
   Prints the number of odd-sum runs, the number of distinct odd sums, L = sum (r-1), Q = sum C(r,2), max r,
   and the histogram.  Exact (counts saturate at 65535, far above what occurs). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); long cap=1<<20,n=0; long long*a=malloc(cap*sizeof*a),x;
  while(fscanf(f,"%lld",&x)==1){ if(n==cap){cap*=2;a=realloc(a,cap*sizeof*a);} a[n++]=x; }
  long long*P=malloc((n+1)*sizeof*P); P[0]=0; for(long i=0;i<n;i++)P[i+1]=P[i]+a[i];
  long long T=P[n]; uint16_t*c=calloc(T/2+2,sizeof(uint16_t));
  long long runs=0;
  for(long i=0;i<n;i++){ long long pi=P[i]; for(long j=i+1;j<=n;j++){ long long d=P[j]-pi; if(d&1){ runs++; if(c[d>>1]<65535) c[d>>1]++; } } }
  long long hist[64]={0},distinct=0,L=0,Q=0; int mx=0;
  for(long long s=0;s<=T/2;s++){ int r=c[s]; if(r){ distinct++; L+=r-1; Q+=(long long)r*(r-1)/2; if(r>mx)mx=r; hist[r<63?r:63]++; } }
  printf("n=%ld odd-sum runs=%lld distinct odd sums=%lld L=%lld Q=%lld max r=%d\nhistogram r:count ",n,runs,distinct,L,Q,mx);
  for(int r=1;r<64;r++) if(hist[r]) printf(" %d:%lld",r,hist[r]); printf("\n"); return 0; }
