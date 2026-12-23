import sys,re,collections
import os
A=os.path.dirname(os.path.abspath(__file__))
def nsums(vals):
    n=len(vals); P=[0]
    for v in vals: P.append(P[-1]+v)
    s=[P[j]-P[i] for i in range(n) for j in range(i+1,n+1)]
    return len(s), len(set(s)), collections.Counter(s)
cnt=collections.Counter(); bad=0; fmt=None
for line in open(A+'/sequences/odd_perfect.txt'):
    line=line.strip()
    if not line or line.startswith('#'): continue
    m=re.match(r'^(\d+)\s+(\d+)\s*:\s*(.*)$',line)
    if not m: bad+=1; continue
    n=int(m.group(1)); vals=list(map(int,m.group(3).split()))
    # values may be given as v (1..n) or as odd numbers 3..2n+1
    if sorted(vals)==list(range(1,n+1)): odd=[2*v+1 for v in vals]; fmt='v'
    elif sorted(vals)==list(range(3,2*n+2,2)): odd=vals; fmt='odd'
    else: bad+=1; continue
    N,D,_=nsums(odd)
    if N!=n*(n+1)//2 or D!=N: bad+=1
    else: cnt[n]+=1
print('format',fmt,'bad lines',bad,'total verified perfect',sum(cnt.values()))
print('counts per n:',dict(sorted(cnt.items())))
# the log's witnesses
for line in open(os.path.join(A,'synthesis','odd_perfect.log')):
    m=re.match(r'^n=(\d+)\s+at most (\d+) repeated sums: (\d+) arrangements.*e\.g\. ([\d ]+)$',line.strip())
    if m:
        n=int(m.group(1)); vals=list(map(int,m.group(4).split()))
        ok=sorted(vals)==list(range(3,2*n+2,2)); N,D,C=nsums(vals)
        rep=[k for k,c in C.items() if c>1]
        print(f"log n={n} claimed<= {m.group(2)} repeats, count {m.group(3)}: perm_ok={ok} runs={N} distinct={D} repeated_values={rep}")
