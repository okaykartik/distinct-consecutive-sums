from fractions import Fraction as F
from itertools import combinations
import os; src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'check_level_formula.py')).read().split("KMAX=int")[0]
ns={}; exec(src,ns)
ceiling=ns['ceiling']
def pieces(K,behind):
    """closed form with every hypothesis made explicit; returns (N or None, why)"""
    js=sorted(behind); m=len(js); x=[2*j-1 for j in js]; y=[2*i-1 for i in range(1,m+1)]; S=sum(x)
    front=[j for j in range(1,K+1) if j not in behind]
    NEAR=F(0); p=None
    if m>0:
        g=lambda q: m*K-q*K+q*q
        p=m
        while p+1<=K and g(p+1)>0: p+=1
        if p>=K or K-2*p-1<=0: return None,'near crossing does not exist (g stays positive)'
        if not all((K-r) in front for r in range(0,p+1)): return None,'a top level is behind'
        for q in range(m,p): NEAR+=g(q)+g(q+1)
        NEAR+=F(g(p)**2,K-2*p-1)
    sig=[K-(2*f-1) for f in front]; h=[S]; n=0
    for i,s in enumerate(sig,1):
        if s<=0: break
        h.append(h[-1]-s)
        if h[i]>0: n=i
        else: break
    FAR=F(0)
    for i in range(1,n+1): FAR+=h[i-1]+h[i]
    if h[n]>0:
        if n>=len(sig) or sig[n]<=0: return None,'far crossing does not exist before the slices stop falling'
        FAR+=F(h[n]**2,sig[n])
    N=(K-2*m)**2*(K-8*m)+2*(K+4*m)+3*sum((a-3*b)**2 for a,b in zip(x,y))+6*FAR+6*NEAR
    return N,'ok'
import collections
res=collections.Counter(); ex=[]
for K in range(1,15):
    for m in range(0,min(4,K-1)+1):
        for behind in combinations(range(1,K+1),m):
            Nf,why=pieces(K,set(behind))
            if Nf is None: res[why]+=1; continue
            N=96*K**3*(F(13,32)-ceiling(K,set(behind)))
            if Nf==N: res['formula = exact ceiling']+=1
            else:
                res['formula differs although every stated hypothesis holds']+=1
                if len(ex)<8: ex.append((K,behind,str(N),str(Nf)))
print('K = 1..14, at most 4 levels behind:')
for k,v in res.most_common(): print(f'  {v:6d}  {k}')
print('examples of differences:',ex)
