/* distinct run sums of a permutation given as binary int32; prints n and the count */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); fseek(f,0,SEEK_END); long n=ftell(f)/4; fseek(f,0,SEEK_SET);
  int32_t*a=malloc(n*4); if(fread(a,4,n,f)!=(size_t)n) return 1;
  long long*P=malloc((n+1)*sizeof*P); P[0]=0; for(long i=0;i<n;i++)P[i+1]=P[i]+a[i];
  long long T=P[n]; uint64_t*bits=calloc(T/64+2,8); long long distinct=0;
  for(long i=0;i<n;i++){ long long pi=P[i]; for(long j=i+1;j<=n;j++){ long long d=P[j]-pi; uint64_t m=1ULL<<(d&63);
      if(!(bits[d>>6]&m)){ bits[d>>6]|=m; distinct++; } } }
  printf("%ld %lld\n",n,distinct); return 0; }
