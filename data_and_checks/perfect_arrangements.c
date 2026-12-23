/* Counts the arrangements of the n values a, a+d, ..., a+(n-1)d with all run sums distinct (exhaustive depth-first
   search), up to reversal.  usage: perfect a d nmax   (a = 1, d = 2: the odd numbers 1,3,...,2n-1; a = 3, d = 2: 3,5,...,2n+1) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, a0, d0; static long long cnt; static int val[64], used[64]; static int P[65]; static unsigned char *seen;
static void dfs(int k){
  if(k==n){ cnt++; return; }
  for(int j=0;j<n;j++) if(!used[j]){
    int p=P[k]+val[j], ok=1, i;
    for(i=0;i<=k;i++){ int s=p-P[i]; if(seen[s]){ ok=0; break; } }
    if(!ok) continue;
    for(i=0;i<=k;i++) seen[p-P[i]]=1;
    used[j]=1; P[k+1]=p; dfs(k+1); used[j]=0;
    for(i=0;i<=k;i++) seen[p-P[i]]=0;
  }
}
int main(int argc,char**argv){
  a0=atoi(argv[1]); d0=atoi(argv[2]); int nmax=atoi(argv[3]);
  for(n=1;n<=nmax;n++){
    int T=0; for(int j=0;j<n;j++){ val[j]=a0+j*d0; T+=val[j]; }
    seen=calloc(T+2,1); memset(used,0,sizeof used); P[0]=0; cnt=0; dfs(0);
    printf("n=%d: %lld arrangements with all run sums distinct, %lld up to reversal\n", n, cnt, n==1?cnt:cnt/2); fflush(stdout); free(seen);
  }
  return 0; }
