# Independent check of a found order: no monotone 3-AP among the listed elements, and window rule holds.
import sys
from fractions import Fraction
f, rho, K, W = sys.argv[1], Fraction(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
order = list(map(int, open(f).read().split()))
bl=[]; a=2
for _ in range(K):
    b=int(rho*a); bl.append((a,b)); a=2*b
blk={n:k for k,(a,b) in enumerate(bl) for n in range(a,b+1)}
assert sorted(order)==sorted(blk), "not a permutation of the blocks"
pos={v:i for i,v in enumerate(order)}
for u in order:
    for w in order:
        if blk[w]-blk[u]>W: assert pos[u]<pos[w], ("window",u,w)
bad=[(x,y,2*y-x) for x in order for y in order if x<y and 2*y-x in pos
     and (pos[x]<pos[y]<pos[2*y-x] or pos[x]>pos[y]>pos[2*y-x])]
print("monotone 3-APs:", len(bad), bad[:3]); print("VALID" if not bad else "INVALID")
