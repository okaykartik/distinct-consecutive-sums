import numpy as np, sys, math, random
from fractions import Fraction

def is_prime(p):
    if p<2: return False
    i=2
    while i*i<=p:
        if p%i==0: return False
        i+=1
    return True
def order(g,p):
    x=g%p; k=1
    while x!=1:
        x=x*g%p; k+=1
    return k
def is_primroot(g,p): return order(g%p,p)==p-1
def primroot(p):
    g=2
    while not is_primroot(g,p): g+=1
    return g

# ---- constructions (lists of 1..n) ----
def rand_perm(n,seed=1):
    r=random.Random(seed); a=list(range(1,n+1)); r.shuffle(a); return a
def welch(p,g=None):          # n=p-1, pi(i)=g^(i+1) mod p
    g=g or primroot(p); x=1; out=[]
    for _ in range(p-1):
        x=x*g%p; out.append(x)
    return out
def welch_pairs(p,g=None):    # n=2(p-1): y, n+1-y
    g=g or primroot(p); m=p-1; x=1; out=[]
    for _ in range(m):
        x=x*g%p; out+= [x, 2*m+1-x]
    return out
def open_chain(q):            # n=2q, unit-part open chain (Lean: OpenChainCore.unitPrefixVal), g=-2
    m=q; phi=q-1
    i=[pow(m-2,t+1,m) for t in range(phi+2)]
    pref=[]
    for j in range(2*phi-1):
        if j==0: pref.append(m+1+i[0])
        elif j%2==1: pref.append(m+1+i[j//2+1])
        else: pref.append(m-i[j//2-1])
    s=set(pref); assert len(s)==len(pref)
    rest=[v for v in range(1,2*m+1) if v not in s]
    return pref+rest
def half_orbit(p,g=None):     # n=p: x_0, p-x_{-1}, x_1, p-x_0, ..., x_{m-1}, p-x_{m-2}, p
    g=(p-2) if g is None else g; m=(p-1)//2
    x=[pow(g,t,p) for t in range(m)]
    out=[]
    for t in range(m):
        out+=[x[t], p-x[(t-1)%m]]
    out.append(p)
    return out
def identity(n): return list(range(1,n+1))
def snake(n):
    out=[];lo,hi=1,n
    while lo<=hi:
        out.append(lo); lo+=1
        if lo<=hi: out.append(hi); hi-=1
    return out

def analyze(perm, readings, bins=10):
    n=len(perm); assert sorted(perm)==list(range(1,n+1))
    P=np.zeros(n+1,dtype=np.int64); P[1:]=np.cumsum(np.array(perm,dtype=np.int64))
    Ls=[];Ss=[]
    same_distinct=0
    for L in range(1,n+1):
        s=P[L:]-P[:-L]
        same_distinct+=len(np.unique(s))
        Ss.append(s); Ls.append(np.full(len(s),L,dtype=np.int64))
    S=np.concatenate(Ss); Lv=np.concatenate(Ls)
    N=len(S); res={}
    res['n']=n; res['runs']=N; res['E']=same_distinct/n**2; res['same_loss']=(N-same_distinct)/n**2
    for (A,B) in readings:
        v=A*S+B*Lv
        o=np.lexsort((Lv,v))            # by value, then length (stable => position)
        vs=v[o]; ls=Lv[o]
        dup=np.zeros(N,dtype=bool); dup[1:]=vs[1:]==vs[:-1]
        cnt=N-int(dup.sum())
        prof=np.bincount(np.minimum((ls[dup]*bins)//n,bins-1),minlength=bins)/n**2
        # parity split of loss (even/odd length)
        lossE=int((dup&(ls%2==0)).sum())/n**2; lossO=int((dup&(ls%2==1)).sum())/n**2
        res[(A,B)]=dict(c=cnt/n**2, loss=(N-cnt)/n**2, cross=(same_distinct-cnt)/n**2, prof=prof, lossE=lossE, lossO=lossO)
    return res

def rand_model(A): return (A/2)*(1-(A/2)*(1-math.exp(-2/A)))
