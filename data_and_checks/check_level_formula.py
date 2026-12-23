"""Independent exact check of the finite-K level formula (the 'Book proof' the owner pasted on 2026-12-22).

Written from the statement alone (no code of the project is imported).  Exact rational arithmetic.

Model.  The even half has width 1/2 and is cut into K levels j = 1..K of width 1/(2K); level j has "sum-length"
(2j-1)/(4K^2).  A layout puts the levels j_1 < ... < j_m behind the odd block (largest nearest the block) and the
other levels in front (largest nearest the block).  Lambda(s) = width of even values within sum-distance s of the
block (both sides).  Ceiling of the layout:

    C = 5/16 + D + m_L*m_R - E,   D = 1/8 - int_0^{1/4} Lambda,   E = int_0^{1/4} (Lambda(s) - 2s)^+ ds,
    m_L = m/(2K), m_R = (K-m)/(2K);          N = 96 K^3 (13/32 - C).

Claim.  If the p+1 highest levels are in front, then
    N = (K-2m)^2 (K-8m) + 2(K+4m) + 3 sum_i (x_i - 3 y_i)^2 + 6 FAR + 6 NEAR,     x_i = 2 j_i - 1, y_i = 2i - 1.
"""
from fractions import Fraction as F
from itertools import combinations
import sys

def side_pieces(levels_nearest_first, K):
    """list of (s0, s1, w0, slope): on [s0,s1] the side's width is w0 + slope*(s-s0)."""
    out=[]; s=F(0); w=F(0)
    for j in levels_nearest_first:
        ds=F(2*j-1,4*K*K); dw=F(1,2*K)
        out.append((s,s+ds,w,dw/ds)); s+=ds; w+=dw
    return out, s, w

def lam_fn(pieces, s_end, w_end):
    def f(s):
        if s>=s_end: return w_end
        for (a,b,w0,sl) in pieces:
            if a<=s<=b: return w0+sl*(s-a)
        return F(0)
    return f

def integrals(K, behind):
    front=[j for j in range(1,K+1) if j not in behind]
    pf,sf,wf=side_pieces(sorted(front,reverse=True),K)
    pb,sb,wb=side_pieces(sorted(behind,reverse=True),K)
    lf=lam_fn(pf,sf,wf); lb=lam_fn(pb,sb,wb)
    pts=sorted(set([F(0),F(1,4)]+[p[0] for p in pf+pb]+[p[1] for p in pf+pb]))
    pts=[p for p in pts if 0<=p<=F(1,4)]
    intL=F(0); E=F(0); G=F(0)
    for a,b in zip(pts,pts[1:]):
        if a==b: continue
        ya=lf(a)+lb(a); yb=lf(b)+lb(b)            # Lambda is linear on [a,b]
        intL+=(ya+yb)/2*(b-a)
        da=ya-2*a; db=yb-2*b                       # Lambda - 2s, linear
        if da>=0 and db>=0: E+=(da+db)/2*(b-a)
        elif da<=0 and db<=0: G+=-(da+db)/2*(b-a)
        else:
            t=a+(b-a)*da/(da-db)                    # zero crossing
            if da>0: E+=da/2*(t-a); G+=-db/2*(b-t)
            else:    G+=-da/2*(t-a); E+=db/2*(b-t)
    return intL,E,G

def ceiling(K, behind):
    m=len(behind); intL,E,G=integrals(K,behind)
    D=F(1,8)-intL; mL=F(m,2*K); mR=F(K-m,2*K)
    C=F(5,16)+D+mL*mR-E
    assert C==F(7,16)-F(1,16)+mL*mR+G-2*E, "area identity from 7/16 fails"
    return C

def formula(K, behind):
    """returns (N, condition_holds) ; N is None when the formula's pieces are undefined."""
    js=sorted(behind); m=len(js)
    x=[2*j-1 for j in js]; y=[2*i-1 for i in range(1,m+1)]; S=sum(x)
    front=[j for j in range(1,K+1) if j not in behind]
    # FAR
    sig=[K-(2*f-1) for f in front]
    h=[S]; n=0
    for i,s in enumerate(sig,1):
        h.append(h[-1]-s)
        if h[i]>0: n=i
        else: break
    FAR=F(0)
    for i in range(1,n+1): FAR+=h[i-1]+h[i]
    if h[n]!=0:
        if n>=len(sig) or sig[n]==0: return None,False
        FAR+=F(h[n]*h[n],sig[n])
    # NEAR
    NEAR=F(0); p=None
    if m>0:
        g=lambda q: m*K-q*K+q*q
        p=m
        if g(m)<=0: return None,False
        while g(p+1)>0: p+=1
        for q in range(m,p): NEAR+=g(q)+g(q+1)
        if K-2*p-1==0: return None,False
        NEAR+=F(g(p)*g(p),K-2*p-1)
        cond=all((K-r) in front for r in range(0,p+1))
    else:
        cond=True
    N=(K-2*m)**2*(K-8*m)+2*(K+4*m)+3*sum((xi-3*yi)**2 for xi,yi in zip(x,y))+6*FAR+6*NEAR
    return N,cond

KMAX=int(sys.argv[1]) if len(sys.argv)>1 else 12
ok=bad=0; off_when_not=same_when_not=undefined=0; best={}
for K in range(1,KMAX+1):
    for m in range(0,min(4,K-1)+1):
        for behind in combinations(range(1,K+1),m):
            C=ceiling(K,set(behind)); N=96*K**3*(F(13,32)-C)
            if K not in best or N<best[K][0]: best[K]=(N,behind,C)
            Nf,cond=formula(K,set(behind))
            if Nf is None: undefined+=1; continue
            if cond:
                if Nf==N: ok+=1
                else: bad+=1; print('MISMATCH under the condition: K',K,'behind',behind,'exact',N,'formula',Nf)
            else:
                if Nf==N: same_when_not+=1
                else: off_when_not+=1
print(f'K = 1..{KMAX}, every set of at most 4 levels behind:')
print(f'  condition holds: formula = exact ceiling in {ok} layouts, differs in {bad}')
print(f'  condition fails: formula differs in {off_when_not} layouts, happens to agree in {same_when_not}; pieces undefined in {undefined}')
print('  least level term N_K over these layouts (levels behind; ceiling):')
for K in sorted(best): print(f'    K={K:2d}  N_K = {str(best[K][0]):>10s}   behind {best[K][1]}   C_K = {best[K][2]} = {float(best[K][2]):.8f}   13/32 - C_K = {F(13,32)-best[K][2]}')
v=F(7,16)-F(1,16)
for K in range(3,9): v-=F(13,32)-best[K][2]
print('7/16 - 1/16 - sum_{K=3..8}(13/32 - C_K) =',v,'=',float(v))
print('23/64 - that =',F(23,64)-v)
