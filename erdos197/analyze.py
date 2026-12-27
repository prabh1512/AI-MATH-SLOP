import sys
from fractions import Fraction
f, rho, K = sys.argv[1], Fraction(sys.argv[2]), int(sys.argv[3])
order=list(map(int,open(f).read().split()))
bl=[]; a=2
for _ in range(K):
    b=int(rho*a); bl.append((a,b)); a=2*b
blk={n:k for k,(a,b) in enumerate(bl) for n in range(a,b+1)}
# run-length of block labels
runs=[]; 
for v in order:
    k=blk[v]
    if runs and runs[-1][0]==k: runs[-1][1].append(v)
    else: runs.append([k,[v]])
for k,vs in runs:
    a,b=bl[k]; rel=[round((v-a)/(b-a),2) for v in vs]
    print(f"block {k} x{len(vs):3d}: rel.pos min {min(rel):.2f} max {max(rel):.2f}" + (f"  values {vs}" if len(vs)<=12 else ""))
