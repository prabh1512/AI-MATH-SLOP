# Blocks I_k=[a_k,b_k], b_k=floor(rho*a_k), a_{k+1}=2*b_k. Order = concatenation of per-block orders.
# Per block: no monotone 3AP inside; for y<z in I with 2y-z in an earlier block: z precedes y.
import sys, itertools
from fractions import Fraction
from pysat.solvers import Cadical153
def blocks(rho, a0, K):
    out=[]; a=a0
    for _ in range(K):
        b=int(rho*a); out.append((a,b)); a=2*b
    return out
def check_cross(bl):  # brute-force: list AP types crossing blocks (sanity)
    S={}; 
    for i,(a,b) in enumerate(bl):
        for n in range(a,b+1): S[n]=i
    bad=0
    for x in S:
        for y in S:
            if y<=x: continue
            z=2*y-x
            if z in S and len({S[x],S[y],S[z]})>1 and not (S[x]<S[y]==S[z]): bad+=1
    return bad
def solve_block(I, old):
    var={}
    def v(p,q):
        if p<q: return var.setdefault((p,q),len(var)+1)
        return -var.setdefault((q,p),len(var)+1)
    s=Cadical153()
    for p,q,r in itertools.combinations(I,3):
        s.add_clause([-v(p,q),-v(q,r),v(p,r)]); s.add_clause([v(p,q),v(q,r),-v(p,r)])
    Iset=set(I)
    for p in I:
        for d in range(1,len(I)):
            q,r=p+d,p+2*d
            if r not in Iset: break
            s.add_clause([-v(p,q),-v(q,r)]); s.add_clause([-v(r,q),-v(q,p)])
    ncon=0
    for y in I:
        for z in I:
            if z>y and (2*y-z) in old: s.add_clause([v(z,y)]); ncon+=1
    return s.solve(), ncon
rho=Fraction(sys.argv[1]); K=int(sys.argv[2]); a0=int(sys.argv[3]) if len(sys.argv)>3 else 2
bl=blocks(rho,a0,K)
print("rho",float(rho),"blocks",bl, "lower density formula",float((rho-1)/(2*rho-1)))
bl2=blocks(rho,a0,min(K,6)); print("sanity: forbidden cross-APs in first blocks:",check_cross(bl2))
old=set()
for (a,b) in bl:
    I=list(range(a,b+1))
    if len(I)>130: print("stop (block too big for quick SAT)"); break
    ok,nc=solve_block(I,old); print(f"block [{a},{b}] size {len(I)} constraints {nc}: {'SAT' if ok else 'UNSAT'}",flush=True)
    old|=set(I)
