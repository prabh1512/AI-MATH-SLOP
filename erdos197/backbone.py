# Backbone of the feasible [A, 2A+C] problem: pair relations x<y forced in every valid order.
import itertools, resource, sys
resource.setrlimit(resource.RLIMIT_AS, (2*2**30, 2*2**30))
from pysat.solvers import Cadical153
A=int(sys.argv[1]); C=int(sys.argv[2]); B=2*A+C
I=list(range(A,B+1)); Is=set(I); var={}
def v(p,q):
    if p<q: return var.setdefault((p,q),len(var)+1)
    return -var.setdefault((q,p),len(var)+1)
s=Cadical153()
for p,q,r in itertools.combinations(I,3):
    s.add_clause([-v(p,q),-v(q,r),v(p,r)]); s.add_clause([v(p,q),v(q,r),-v(p,r)])
for x in I:
    for d in range(1,B):
        y,z=x+d,x+2*d
        if z>B: break
        s.add_clause([-v(x,y),-v(y,z)]); s.add_clause([-v(z,y),-v(y,x)])
for n in I:
    m=-(-n//2)
    if A<=m<n: s.add_clause([v(n,m)])
assert s.solve()
forced=[]
for p,q in itertools.combinations(I,2):
    a=s.solve(assumptions=[v(p,q)]); b=s.solve(assumptions=[-v(p,q)])
    if not b: forced.append((p,q))      # p before q forced
    elif not a: forced.append((q,p))
print(f"A={A} B=2A+{C}: {len(forced)} forced relations (of {len(I)*(len(I)-1)//2} pairs)")
o=lambda n: n-A
for (x,y) in forced: print(f"  {o(x)} before {o(y)}")
