# Plain AP-free orders of [1,N], with "evens locally early" fixed (n before n+1 for even n).
# For which odd/even pairs (o,e) is "o before e" still possible?  (Separation would say: never.)
import itertools, resource, sys
resource.setrlimit(resource.RLIMIT_AS, (2*2**30, 2*2**30))
from pysat.solvers import Cadical153
N=int(sys.argv[1]); I=list(range(1,N+1)); var={}
def v(p,q):
    if p<q: return var.setdefault((p,q),len(var)+1)
    return -var.setdefault((q,p),len(var)+1)
s=Cadical153()
for p,q,r in itertools.combinations(I,3):
    s.add_clause([-v(p,q),-v(q,r),v(p,r)]); s.add_clause([v(p,q),v(q,r),-v(p,r)])
for x in I:
    for d in range(1,N):
        y,z=x+d,x+2*d
        if z>N: break
        s.add_clause([-v(x,y),-v(y,z)]); s.add_clause([-v(z,y),-v(y,x)])
s.add_clause([v(2,3)])   # evens locally early
viol=[(o,e) for o in I for e in I if o%2==1 and e%2==0 and s.solve(assumptions=[v(o,e)])]
print(f"N={N}: odd-before-even possible for {len(viol)} pairs:", viol)
