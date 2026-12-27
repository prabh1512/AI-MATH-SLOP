# Finite check of the 4-guard theorem: no AP-free order of {u..u+3} U [P,Q] in which u..u+3 all precede [P,Q],
# whenever P >= u+4 and Q + u >= 2P + 9.  Also report the smallest Q that is infeasible (sharpness of the constant).
import itertools, resource
resource.setrlimit(resource.RLIMIT_AS, (2*2**30, 2*2**30))
from pysat.solvers import Cadical153
def feasible(u,P,Q):
    G=[u,u+1,u+2,u+3]; E=G+list(range(P,Q+1)); Es=set(E); var={}
    def v(p,q):
        if p<q: return var.setdefault((p,q),len(var)+1)
        return -var.setdefault((q,p),len(var)+1)
    s=Cadical153()
    for p,q,r in itertools.combinations(E,3):
        s.add_clause([-v(p,q),-v(q,r),v(p,r)]); s.add_clause([v(p,q),v(q,r),-v(p,r)])
    for x in E:
        for y in E:
            z=2*y-x
            if y>x and z in Es: s.add_clause([-v(x,y),-v(y,z)]); s.add_clause([-v(z,y),-v(y,x)])
    for g in G:
        for n in range(P,Q+1): s.add_clause([v(g,n)])
    return s.solve()
bad=0
for u in (0,1,2,3,5,8,13):
    for P in (u+4,u+5,u+7,u+10,u+15,u+22):
        Q=2*P+9-u
        if feasible(u,P,Q): bad+=1; print("COUNTEREXAMPLE",u,P,Q)
        q=P+3
        while feasible(u,P,q): q+=1
        print(f"u={u:2d} P={P:2d}: bound Q=2P+9-u={Q:3d} infeasible; true threshold Q={q:3d} (2P-u+{q-2*P+u})",flush=True)
print("counterexamples:",bad)
