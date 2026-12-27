# Is [A, 2A+6] infeasible for larger A, and is [A, 2A+3] feasible (so the constant stays ~4-6)?
import sys; sys.argv=[sys.argv[0],'0','0']
exec(open('threshold.py').read().split('for A in range')[0])
for A in (40,48,56,64,80,100,128):
    r6=feasible(A,2*A+6); r3=feasible(A,2*A+3)
    print(f"A={A:3d}: [A,2A+6] {'FEASIBLE' if r6 else 'infeasible'};  [A,2A+3] {'feasible' if r3 else 'INFEASIBLE'}", flush=True)
