# Plain AP-free orders of [A,B] (no guards): can odd and even classes interleave in both directions?
import itertools, resource, sys
resource.setrlimit(resource.RLIMIT_AS, (2*2**30, 2*2**30))
from pysat.solvers import Cadical153
def solver(A,B,guards=False):
    I=list(range(A,B+1)); var={}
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
    if guards:
        for n in I:
            m=-(-n//2)
            if A<=m<n: s.add_clause([v(n,m)])
    return s,v
A=40; B=2*A+3
for g in (False,True):
    s,v=solver(A,B,g)
    # count interior odd/even pairs that can go each way, and test a 'mixed' pattern
    mid=[n for n in range(A+6,B-5)]
    both=sum(1 for o in mid for e in mid if o%2==1 and e%2==0 and s.solve(assumptions=[v(o,e)]) and s.solve(assumptions=[v(e,o)]))
    tot=sum(1 for o in mid for e in mid if o%2==1 and e%2==0)
    mixed=s.solve(assumptions=[v(A+10,A+21), v(A+31,A+20)])   # an even before an odd AND an odd before an even
    print(f"guards={g}: interior odd/even pairs free in both directions: {both}/{tot};  crossing pattern possible: {mixed}")
