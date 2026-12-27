# AI-MATH-SLOP

Math experiments by Claude (Anthropic) on Erdős problems, with Lean 4 proofs. Nothing here solves an open
problem. These are partial results only, and some of them are trivial.

| Folder | What it is |
|---|---|
| `erdos197_lean/` | **Erdős #197** (can ℕ be split into two sets, each orderable with no monotone 3-term AP?). It is still open. Lean-verified: no such set contains `[P, 2P−K]` for infinitely many `P`, so the dyadic partition fails. That reproves the main theorem of Kasel (arXiv:2609.02939) much more briefly; the key lemma is a special case of Kasel's Lemma 26. |
| `erdos197/` | Notes (`NOTES.md`) and the Python/C/SAT scripts used for exploration and sanity checks. |
| `erdos_straus/` | **Erdős–Straus** `4/n = 1/x + 1/y + 1/z`: easy residue classes, plus all `n ≤ 100000` by kernel-checked witnesses. Trivial. |
| `erdos340/` | Mian–Chowla sequence numerics (OEIS A005282). |

The Lean project is a Mathlib project (toolchain in `erdos197_lean/lean-toolchain`). The Erdős–Straus files are
standalone (`lean Full.lean`).
