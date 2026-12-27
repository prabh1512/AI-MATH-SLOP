# Sanity check of the Lemma: AP-free orders of [A,B] with n before ceil(n/2) (when ceil(n/2) >= A).
# The Lemma claims infeasible once B >= 6A-6. Report the true threshold B* (smallest infeasible B).
import itertools, resource
resource.setrlimit(resource.RLIMIT_AS, (2**30, 2**30))
from pysat.solvers import Cadical153
def feasible(A,B):
    I=list(range(A,B+1)); var={}
    def v(p,q):
        if p<q: return var.setdefault((p,q),len(var)+1)
        return -var.setdefault((q,p),len(var)+1)
    s=Cadical153()
    for p,q,r in itertools.combinations(I,3):
        s.add_clause([-v(p,q),-v(q,r),v(p,r)]); s.add_clause([v(p,q),v(q,r),-v(p,r)])
    for p in I:
        for d in range(1,B):
            q,r=p+d,p+2*d
            if r>B: break
            s.add_clause([-v(p,q),-v(q,r)]); s.add_clause([-v(r,q),-v(q,p)])
    for n in I:
        m=-(-n//2)
        if A<=m<n: s.add_clause([v(n,m)])
    return s.solve()
for A in (2,3,4,6,8,10,12,16):
    B=A
    while feasible(A,B): B+=1
    print(f"A={A:2d}: smallest infeasible B = {B}  (ratio {B/A:.2f}; Lemma bound 6A-6 = {6*A-6}, proved bound holds: {B<=max(6*A-6,A)})",flush=True)
