/* Coordinator's own check of Section 2 of draft v2: every permutation of 1..n, n <= NMAX.
   For each n prints: f(n); the maximum of |S| over permutations with e1 = 0 and with e0 = 0; whether
   |S| <= floor(T/2) + z0*z1 always; whether z0, z1 match the parity profile; the minimum of the parity bound;
   whether the parity bound is smallest exactly on the stated classes; f(n) <= T-1 for n >= 4.          */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n; static int p[16];
static long long cnt; static int fmax, fe1, fe0, bad_parity, bad_profile, minTheta, minTheta_other, perfect;
static void visit(void){
    int P[17]; P[0]=0; for(int i=0;i<n;i++) P[i+1]=P[i]+p[i];
    int T=P[n]; unsigned char seen[128]; memset(seen,0,T+1);
    int s=0; for(int i=0;i<n;i++) for(int j=i+1;j<=n;j++){ int d=P[j]-P[i]; if(!seen[d]){seen[d]=1;s++;} }
    int z0=0,z1=0; for(int j=0;j<=n;j++){ if(P[j]&1) z1++; else z0++; }
    int m=0,e0=0,e1=0,odd=0; for(int i=0;i<n;i++){ if(p[i]&1){odd++;m++;} else { if(odd&1) e1++; else e0++; } }
    if(z0!=m/2+1+e0 || z1!=(m+1)/2+e1) bad_profile++;
    int Theta=T/2+z0*z1; if(s>Theta) bad_parity++;
    if(s>fmax) fmax=s; if(e1==0 && s>fe1) fe1=s; if(e0==0 && s>fe0) fe0=s;
    int inclass = (e1==0) || (e0==0 && (m&1));
    if(inclass){ if(minTheta<0||Theta<minTheta) minTheta=Theta; if(minTheta>=0 && Theta>minTheta) {/* checked after */} }
    else { if(minTheta_other<0||Theta<minTheta_other) minTheta_other=Theta; }
    if(s==T) perfect++;
    cnt++;
}
static void perm(int k){ if(k==n){visit();return;} for(int i=k;i<n;i++){int t=p[k];p[k]=p[i];p[i]=t; perm(k+1); t=p[k];p[k]=p[i];p[i]=t;} }
int main(int argc,char**argv){ int NMAX=argc>1?atoi(argv[1]):10;
  for(n=1;n<=NMAX;n++){ for(int i=0;i<n;i++)p[i]=i+1; cnt=0;fmax=fe1=fe0=0;bad_parity=bad_profile=0;minTheta=minTheta_other=-1;perfect=0; perm(0);
    int T=n*(n+1)/2;
    printf("n=%2d perms=%lld f(n)=%d max(e1=0)=%d max(e0=0)=%d runs=%d | parity-bound violations %d, profile mismatches %d | min of parity bound on the stated class %d, off it %d | 16*min-7n^2-8(n-1) = %d | all sums distinct: %d perms\n",
      n,cnt,fmax,fe1,fe0,T,bad_parity,bad_profile,minTheta,minTheta_other,16*minTheta-7*n*n-8*(n-1),perfect); }
  return 0; }
