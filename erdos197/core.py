# Minimal unsatisfiable core (deletion-based) of the [A, 2A+C] problem: which APs and guards matter.
import itertools, resource, sys
resource.setrlimit(resource.RLIMIT_AS, (2*2**30, 2*2**30))
from pysat.solvers import Cadical153
A=int(sys.argv[1]); C=int(sys.argv[2]); B=2*A+C
I=list(range(A,B+1)); Is=set(I); var={}
def v(p,q):
    if p<q: return var.setdefault((p,q),len(var)+1)
    return -var.setdefault((q,p),len(var)+1)
for p,q in itertools.combinations(I,2): v(p,q)
hard=[]
for p,q,r in itertools.combinations(I,3):
    hard.append([-v(p,q),-v(q,r),v(p,r)]); hard.append([v(p,q),v(q,r),-v(p,r)])
soft={}  # name -> clauses
for x in I:
    for d in range(1,B):
        y,z=x+d,x+2*d
        if z>B: break
        soft[('AP',x,y,z)]=[[-v(x,y),-v(y,z)],[-v(z,y),-v(y,x)]]
for n in I:
    m=-(-n//2)
    if A<=m<n: soft[('G',n,m)]=[[v(n,m)]]
nv=len(var); sel={}
for i,k in enumerate(soft): sel[k]=nv+1+i
s=Cadical153(bootstrap_with=hard)
for k,cls in soft.items():
    for c in cls: s.add_clause([-sel[k]]+c)
keys=list(soft)
assert not s.solve(assumptions=[sel[k] for k in keys])
core=keys[:]
i=0
while i<len(core):           # deletion-based MUS
    trial=core[:i]+core[i+1:]
    if not s.solve(assumptions=[sel[k] for k in trial]): core=trial
    else: i+=1
aps=sorted(k[1:] for k in core if k[0]=='AP'); gs=sorted(k[1:] for k in core if k[0]=='G')
print(f"A={A} C={C}: core has {len(aps)} APs and {len(gs)} guards")
print(" guards (n before ceil(n/2)):", [(n-2*A, m-A) for n,m in gs], "  [as (n-2A, m-A)]")
print(" APs as offsets from A:", [tuple(t-A for t in ap) for ap in aps])
