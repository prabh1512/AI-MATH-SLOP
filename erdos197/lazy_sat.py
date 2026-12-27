# Same problem as window_sat.py, but memory-safe:
#  * transitivity clauses are added lazily (CEGAR): solve, find 3-cycles in the model, add those, repeat
#  * hard address-space cap via setrlimit, plus a live RSS watchdog and a pre-flight size check
#
# Blocks I_k=[a_k,b_k], b_k=floor(rho*a_k), a_{k+1}=2*b_k. Find an order of the union of blocks 0..K-1
# in which every element of block j precedes every element of block j+W+1, with no monotone 3-AP.
import sys, resource, time
from fractions import Fraction
import numpy as np
from pysat.solvers import Cadical153

CAP_GB = float(sys.argv[4]) if len(sys.argv) > 4 else 3.0
resource.setrlimit(resource.RLIMIT_AS, (int(CAP_GB * 2**30),) * 2)   # hard cap: we die, not the desktop

def rss_gb():   # virtual size: this is what RLIMIT_AS counts, so the watchdog fires before the hard cap
    with open('/proc/self/status') as f:
        for line in f:
            if line.startswith('VmSize'): return int(line.split()[1]) / 2**20
def avail_gb():
    with open('/proc/meminfo') as f:
        for line in f:
            if line.startswith('MemAvailable'): return int(line.split()[1]) / 2**20
def guard(where):
    r, a = rss_gb(), avail_gb()
    if r > 0.75 * CAP_GB or a < 1.0:
        print(f"ABORT at {where}: rss={r:.2f}GB available={a:.2f}GB (cap {CAP_GB}GB)", flush=True); sys.exit(2)

rho = Fraction(sys.argv[1]); K = int(sys.argv[2]); W = int(sys.argv[3])
bl = []; a = 2
for _ in range(K):
    b = int(rho * a); bl.append((a, b)); a = 2 * b
E = [n for (a, b) in bl for n in range(a, b + 1)]
n = len(E); idx = {v: i for i, v in enumerate(E)}
blk = np.array([k for k, (a, b) in enumerate(bl) for _ in range(a, b + 1)])

# pre-flight estimate: order variables (pairs within window) and AP clauses
npairs = sum(1 for i in range(n) for j in range(i + 1, n) if blk[j] - blk[i] <= W) if n < 4000 else None
naps = sum(1 for x in E for y in E if x < y and (2 * y - x) in idx)
est_gb = (n * n * 2 + (npairs or 0) * 60 + naps * 2 * 60) / 2**30   # matrices + solver clause storage
print(f"rho={float(rho)} K={K} W={W} blocks={bl}\n elements={n} vars={npairs} APs={naps} est={est_gb:.2f}GB avail={avail_gb():.1f}GB", flush=True)
if npairs is None or est_gb > 0.5 * CAP_GB or est_gb > avail_gb() - 1.5:
    print("REFUSE: instance too large for memory budget"); sys.exit(3)

var = {}
def lit(p, q):   # literal for "E[p] before E[q]" (indices); True/False when fixed by the window rule
    if blk[q] - blk[p] > W: return True
    if blk[p] - blk[q] > W: return False
    if p < q: return var.setdefault((p, q), len(var) + 1)
    return -var.setdefault((q, p), len(var) + 1)
for p in range(n):
    for q in range(p + 1, n):
        lit(p, q)          # create every free pair variable up front (bug fix: missing pairs hid cycles)
s = Cadical153()
def add(lits):
    out = []
    for l in lits:
        if l is True: return
        if l is False: continue
        out.append(l)
    if not out: raise SystemExit("empty clause")
    s.add_clause(out)
neg = lambda l: (not l) if isinstance(l, bool) else -l
for x in E:
    for y in E:
        if y <= x: continue
        z = 2 * y - x
        if z in idx:
            i, j, k = idx[x], idx[y], idx[z]
            add([neg(lit(i, j)), neg(lit(j, k))]); add([neg(lit(k, j)), neg(lit(j, i))])
guard("after AP clauses")

it = 0; added = 0; t0 = time.time()
while True:
    it += 1
    if not s.solve():
        print(f" UNSAT after {it} rounds, {added} transitivity clauses, {time.time()-t0:.0f}s"); break
    model = set(l for l in s.get_model() if l > 0)
    M = np.zeros((n, n), dtype=np.uint8)            # M[i,j]=1 iff i before j
    bi, bj = blk[:, None], blk[None, :]
    M[(bj - bi) > W] = 1
    for (p, q), v in var.items():
        if v in model: M[p, q] = 1
        else: M[q, p] = 1
    guard(f"round {it} matrix")
    # 3-cycles i->j->k->i : (M @ M)[i,k] > 0 and M[k,i] == 1
    MM = (M.astype(np.float32) @ M.astype(np.float32))
    bad = np.argwhere((MM > 0) & (M.T == 1))
    del MM
    guard(f"round {it} cycles")
    if len(bad) == 0:
        order = sorted(range(n), key=lambda i: -int(M[i].sum()))
        print(f" SAT after {it} rounds, {added} transitivity clauses, {time.time()-t0:.0f}s")
        with open(f"order_rho{float(rho)}_K{K}_W{W}.txt", "w") as f: f.write(" ".join(str(E[i]) for i in order) + "\n")
        break
    new = 0
    for i, k in bad[:200000]:
        js = np.nonzero(M[i] & M[:, k])[0]
        j = int(js[0])
        add([neg(lit(i, j)), neg(lit(j, k)), neg(lit(k, i))]); new += 1
    added += new
    if it % 5 == 0: print(f"  round {it}: +{new} (total {added}) rss={rss_gb():.2f}GB", flush=True)
    guard(f"round {it} clauses")
