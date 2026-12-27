# Blocks as in rho_sat. Global order of union of blocks 0..K-1, constraint: every element of block j
# precedes every element of block j+2 (adjacent blocks may interleave arbitrarily).
# Forbid every monotone 3-AP inside the union (relaxation: ignores APs reaching past block K-1).
import sys, itertools
from fractions import Fraction
from pysat.solvers import Cadical153
rho=Fraction(sys.argv[1]); K=int(sys.argv[2]); W=int(sys.argv[3]) if len(sys.argv)>3 else 1
bl=[]; a=2
for _ in range(K):
    b=int(rho*a); bl.append((a,b)); a=2*b
blk={}
for i,(a,b) in enumerate(bl):
    for n in range(a,b+1): blk[n]=i
E=sorted(blk); var={}; s=Cadical153(); TRUE=None
def lit(p,q):   # "p before q"
    if blk[q]-blk[p]>W: return 'T'
    if blk[p]-blk[q]>W: return 'F'
    if p<q: return var.setdefault((p,q),len(var)+1)
    return -var.setdefault((q,p),len(var)+1)
def clause(ls):
    out=[]
    for l in ls:
        if l=='T': return
        if l=='F': continue
        out.append(l)
    s.add_clause(out)
def neg(l): return 'F' if l=='T' else ('T' if l=='F' else -l)
for p,q,r in itertools.combinations(E,3):
    if blk[r]-blk[p]>W+1: continue
    for (x,y,z) in ((p,q,r),(p,r,q),(q,p,r)):
        # transitivity both directions for the triple
        clause([neg(lit(x,y)),neg(lit(y,z)),lit(x,z)]); clause([lit(x,y),lit(y,z),neg(lit(x,z))])
Es=set(E); n_ap=0
for x in E:
    for y in E:
        if y<=x: continue
        z=2*y-x
        if z in Es:
            clause([neg(lit(x,y)),neg(lit(y,z))]); clause([neg(lit(z,y)),neg(lit(y,x))]); n_ap+=1
r=s.solve()
print(f"rho={float(rho)} window={W} blocks={bl} elements={len(E)} APs={n_ap}: {'SAT' if r else 'UNSAT'}")
