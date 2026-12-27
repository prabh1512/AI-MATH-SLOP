# Independent check of Kasel's Theorem 22 at small M: is there an order of (M,2M] with no monotone
# All transitivity clauses are written out, since these instances are tiny.
import sys, itertools, resource
resource.setrlimit(resource.RLIMIT_AS, (2**30, 2**30))   # 1 GB cap
from pysat.solvers import Cadical153
def solve(M, guards=True):
    I=list(range(M+1,2*M+1)); var={}
    def v(p,q):
        if p<q: return var.setdefault((p,q),len(var)+1)
        return -var.setdefault((q,p),len(var)+1)
    s=Cadical153()
    for p,q,r in itertools.combinations(I,3):
        s.add_clause([-v(p,q),-v(q,r),v(p,r)]); s.add_clause([v(p,q),v(q,r),-v(p,r)])
    for p in I:
        for d in range(1,M):
            q,r=p+d,p+2*d
            if r>2*M: break
            s.add_clause([-v(p,q),-v(q,r)]); s.add_clause([-v(r,q),-v(q,p)])
    if guards:
        b=lambda j:M+j; t=lambda i:2*M-i
        for (ti,bj) in ((5,5),(3,6),(10,3)): s.add_clause([v(t(ti),b(bj))])
    return s.solve()
for M in (16,24,32,40,48,17,18,20,28,36):
    print(f"M={M:2d} (M mod 8 = {M%8}): with guards {'SAT' if solve(M) else 'UNSAT'}, without guards {'SAT' if solve(M,False) else 'UNSAT'}", flush=True)
