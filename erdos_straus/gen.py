import sys
from math import gcd
N=int(sys.argv[1])
def factor(m):
    f={};p=2
    while p*p<=m:
        while m%p==0: f[p]=f.get(p,0)+1; m//=p
        p+=1
    if m>1: f[m]=f.get(m,0)+1
    return f
def divisors(f):
    ds=[1]
    for p,e in f.items(): ds=[d*p**k for d in ds for k in range(e+1)]
    return ds
def find(n):
    x=n//4+1
    while True:
        a,b=4*x-n,n*x; g=gcd(a,b); a//=g; b//=g
        # 1/y+1/z=a/b  <=>  (a y - b)(a z - b) = b^2
        f={p:2*e for p,e in factor(b).items()}
        best=None
        for d in divisors(f):
            if (d+b)%a==0 and (b*b//d+b)%a==0:
                y,z=(d+b)//a,(b*b//d+b)//a
                if best is None or max(y,z)<max(best): best=(min(y,z),max(y,z))
        if best: return (x,)+best
        x+=1
out=[]
for n in range(13,N+1,12):
    x,y,z=find(n); assert x>0 and y>0 and z>0 and 4*x*y*z==n*(y*z+x*z+x*y)
    out.append(f"({x},{y},{z})")
print(f"-- witnesses for n = 13, 25, 37, ..., {13+12*(len(out)-1)}  ({len(out)} entries)")
print("namespace ErdosStraus")
C=250; chunks=[out[i:i+C] for i in range(0,len(out),C)]
for i,c in enumerate(chunks):
    print(f"def certs{i} : List (Nat × Nat × Nat) := [\n  " + ",\n  ".join(c) + "]")
print("def certs : List (Nat × Nat × Nat) :=\n  " + " ++\n  ".join(f"certs{i}" for i in range(len(chunks))))
print("end ErdosStraus")
