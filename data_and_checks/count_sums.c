/* Reads a permutation (one integer per line) and prints: n, number of distinct run sums, number of distinct odd
   run sums, number of runs with odd sum.  Exact; a bitset over [0, n(n+1)/2]. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); if(!f){perror("open");return 1;}
  long cap=1<<20,n=0; long long*a=malloc(cap*sizeof*a); long long x;
  while(fscanf(f,"%lld",&x)==1){ if(n==cap){cap*=2;a=realloc(a,cap*sizeof*a);} a[n++]=x; }
  long long*P=malloc((n+1)*sizeof*P); P[0]=0; for(long i=0;i<n;i++)P[i+1]=P[i]+a[i];
  long long T=P[n]; uint64_t*bits=calloc(T/64+2,8);
  long long distinct=0,dodd=0,rodd=0;
  for(long i=0;i<n;i++){ long long pi=P[i]; for(long j=i+1;j<=n;j++){ long long d=P[j]-pi; uint64_t m=1ULL<<(d&63);
      if(d&1) rodd++;
      if(!(bits[d>>6]&m)){ bits[d>>6]|=m; distinct++; if(d&1) dodd++; } } }
  printf("%ld %lld %lld %lld\n",n,distinct,dodd,rodd); return 0; }
