# For A = {n >= 1 : bit-length of n is odd} = U_j [4^j, 2*4^j), enumerate block by block.
# Block I=[L,2L), earlier elements P = A ∩ [1,L). Find an order of I with:
#  (a) no monotone 3-AP inside I
#  (b) for x in P, y<z in I with x+z=2y: z precedes y  (else x,y,z is increasing in position)
import sys, itertools
from pysat.solvers import Cadical153
def solve(L, Aset):
    I=list(range(L,2*L)); n=len(I); P=[x for x in range(1,L) if x in Aset]
    var={}
    def v(a,b):  # literal "a before b"
        if a<b: return var.setdefault((a,b),len(var)+1)
        return -var.setdefault((b,a),len(var)+1)
    S=Cadical153()
    for a,b,c in itertools.permutations(I,3):
        if a<b<c or True:
            pass
    # transitivity: a<b<c (values) all 6 orientations reduce to 2 clauses per unordered triple
    for a,b,c in itertools.combinations(I,3):
        S.add_clause([-v(a,b),-v(b,c),v(a,c)]); S.add_clause([v(a,b),v(b,c),-v(a,c)])
    for a in I:
        for d in range(1,L):
            b,c=a+d,a+2*d
            if c>=2*L: break
            S.add_clause([-v(a,b),-v(b,c)]); S.add_clause([-v(c,b),-v(b,a)])
    Ps=set(P)
    for y in I:
        for z in range(y+1,2*L):
            if 2*y-z in Ps: S.add_clause([v(z,y)])
    ok=S.solve()
    if not ok: return None
    m=set(l for l in S.get_model() if l>0)
    key=lambda a: sum(1 for b in I if b!=a and (v(b,a) in m if v(b,a)>0 else -v(b,a) not in m))
    return sorted(I,key=key)
A=set(n for n in range(1,1<<20) if n.bit_length()%2==1)
for j in range(1,int(sys.argv[1])+1):
    L=4**j; r=solve(L,A); print(L, 'SAT' if r else 'UNSAT', r if r and L<=16 else '', flush=True)
