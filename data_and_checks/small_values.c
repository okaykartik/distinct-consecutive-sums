/* Coordinator's own enumeration for Appendix C: all permutations of 1..n with first entry a (argv[2]), no pruning,
   no symmetry.  For the values pi(i) and for 2pi(i)+1 it prints the largest and smallest number of distinct run
   sums, how many permutations attain the largest, and the number of permutations visited.
   usage: small_values n first      (run for first = 1..n and combine)                                          */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, used[32], P1[32], P2[32];
static int c1[512], c2[1024];
static int d1, d2;
static long long visited, cmax1, cmax2;
static int max1, min1, max2, min2;
static void rec(int k){
    if(k==n){ visited++;
        if(d1>max1){max1=d1;cmax1=1;} else if(d1==max1) cmax1++;
        if(d1<min1) min1=d1;
        if(d2>max2){max2=d2;cmax2=1;} else if(d2==max2) cmax2++;
        if(d2<min2) min2=d2;
        return; }
    for(int v=1;v<=n;v++){ if(used[v]) continue; used[v]=1;
        int p1=P1[k]+v, p2=P2[k]+2*v+1; P1[k+1]=p1; P2[k+1]=p2;
        for(int j=0;j<=k;j++){ if(c1[p1-P1[j]]++==0) d1++; if(c2[p2-P2[j]]++==0) d2++; }
        rec(k+1);
        for(int j=0;j<=k;j++){ if(--c1[p1-P1[j]]==0) d1--; if(--c2[p2-P2[j]]==0) d2--; }
        used[v]=0; }
}
int main(int argc,char**argv){ n=atoi(argv[1]); int a=atoi(argv[2]);
    max1=max2=-1; min1=min2=1<<30; P1[0]=P2[0]=0;
    used[a]=1; P1[1]=a; P2[1]=2*a+1; c1[a]=1; c2[2*a+1]=1; d1=d2=1;
    rec(1);
    printf("%d %d %d %d %lld %d %d %lld %lld\n",n,a,max1,min1,cmax1,max2,min2,cmax2,visited); return 0; }
