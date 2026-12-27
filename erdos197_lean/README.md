# erdos197_lean

Lean 4 + Mathlib proofs about Erdős Problem #197. Build with `lake exe cache get && lake build`.

- `Erdos197Lean/IntervalObstruction.lean`: no 3-permutable set contains `[P, 6P]` for infinitely many `P`.
- `Erdos197Lean/DoublingObstruction.lean`: for every fixed `K`, no 3-permutable set contains `[P, 2P - K]`
  for infinitely many `P`. Corollary: the dyadic partition fails (reproves Kasel, arXiv:2609.02939, Thm 21).

Both files have no `sorry` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
