# Restrict the [A,2A+C] problem to windows of half-width W around the dyadic points A + pA/2^q.
# If the restricted problem is UNSAT, so is the full one (restriction of a valid order stays valid).
import itertools, resource, sys
resource.setrlimit(resource.RLIMIT_AS, (2*2**30, 2*2**30))
from pysat.solvers import Cadical153
def instance(A, C, q, W):
    E=set()
    for p in range(2**q+1):
        c=A+(p*A)//2**q
        for w in range(-W,W+1):
            n=c+w
            if A<=n<=2*A+C: E.add(n)
    return sorted(E)
def feasible(E, A):
    var={}; Es=set(E)
    def v(p,q):
        if p<q: return var.setdefault((p,q),len(var)+1)
        return -var.setdefault((q,p),len(var)+1)
    s=Cadical153()
    for p,q,r in itertools.combinations(E,3):
        s.add_clause([-v(p,q),-v(q,r),v(p,r)]); s.add_clause([v(p,q),v(q,r),-v(p,r)])
    for x in E:
        for y in E:
            if y>x and 2*y-x in Es:
                z=2*y-x; s.add_clause([-v(x,y),-v(y,z)]); s.add_clause([-v(z,y),-v(y,x)])
    for n in E:
        m=-(-n//2)
        if m in Es and A<=m<n: s.add_clause([v(n,m)])
    return s.solve()
C=6
for (q,W) in [(1,6),(1,12),(2,6),(2,12),(3,8),(3,12)]:
    A=2**q*100003
    E=instance(A,C,q,W)
    print(f"q={q} W={W}: {len(E)} elements -> {'SAT (no local contradiction)' if feasible(E,A) else 'UNSAT (local contradiction!)'}",flush=True)
