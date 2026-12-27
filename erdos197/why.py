# Classify violations of rule: stage = block + (n odd), within stage sort by bit-reversed n XOR flips
import sys
from fractions import Fraction
rho=Fraction(31,20); K=6; L=4; g=0x9
bl=[]; a=2
for _ in range(K):
    b=int(rho*a); bl.append((a,b)); a=2*b
blk={n:k for k,(a,b) in enumerate(bl) for n in range(a,b+1)}
def rev(n): return int(format(n,'040b')[::-1],2)
flips=sum(1<<(39-i) for i in range(L) if g>>i&1)
key=lambda n:(blk[n]+(n&1), rev(n)^flips)
order=sorted(blk,key=key); pos={v:i for i,v in enumerate(order)}
from collections import Counter
C=Counter(); ex={}
for x in blk:
    for y in blk:
        if y<=x: continue
        z=2*y-x
        if z in pos and (pos[x]<pos[y]<pos[z] or pos[x]>pos[y]>pos[z]):
            t=(blk[x],blk[y],blk[z], x&1, y&1, z&1, 'inc' if pos[x]<pos[y] else 'dec')
            C[t]+=1; ex.setdefault(t,(x,y,z))
for t,c in C.most_common(): print("blocks",t[:3],"parities",t[3:6],t[6],"count",c,"e.g.",ex[t])
