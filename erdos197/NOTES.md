# Erdős #197 — working notes (math, not search)

Problem. Can ℕ = A ⊔ B with each of A, B admitting an enumeration of order type ω
with no monotone 3-term AP?  (Open; dyadic partition refuted by Kasel, arXiv:2609.02939.)

Throughout, a "monotone AP" in an enumeration is x<y<z with z=2y−x and the position of y
strictly between the positions of x and z.

## 1. Predecessor-reflection criterion
An enumeration of S has no monotone 3-AP  ⇔  for every y ∈ S, with P_y its set of predecessors:
x ∈ P_y and 2y−x ∈ S  ⇒  2y−x ∈ P_y.
(Proof: a monotone AP is exactly x before y before z with z = 2y−x.)

Record lemma. If y exceeds everything before it, then 2y − P_y ⊆ ℕ∖S
(every 2y−x is > y, hence not yet placed).

## 2. Reformulation as a 2-colouring problem
#197 ⇔ there is a bijection π: ℕ → ℕ (an ω-enumeration) and χ: ℕ → {0,1}
such that no π-monotone 3-AP is monochromatic.

(⇒) interleave the two enumerations f(0), g(0), f(1), g(1), …; colour by part.
(⇐) A = χ⁻¹(0), B = χ⁻¹(1) in π-order. Both are infinite: if A were finite, B ⊇ [N,∞),
a translate of ℕ, and DEGS gives a monotone 3-AP in B.

By compactness (Tychonoff on {0,1}^ℕ, edges finite): #197 ⇔ ∃ π such that every *finite*
set of π-monotone 3-APs is 2-colourable.

Constraint: no π can have all its monotone APs of odd difference (then χ = parity would work,
but the even numbers, an affine copy of ℕ, would need an AP-free ω-order: DEGS forbids it).

## 3. 2-adic lemma
Order any set of integers lexicographically by binary digits from the least significant end,
with an arbitrary choice at each node of which child comes first. Then no 3-AP is monotone.
Proof: for x, x+d, x+2d with v = v₂(d), the outer terms agree on bit v, the middle differs,
so the middle is first or last of the three.

Such an order of S has type ω ⇔ S converges 2-adically to some α ∈ ℤ₂ with α ∉ S
(S∖(α+2ᵏℤ) finite ∀k), forcing density 0.

## 4. Block + tree reduction
Blocks D_j = [N_j, N_{j+1}) with N_{j+1} ≥ 2N_j, placed in increasing j, each in a 2-adic tree
order T_j. Then every monotone 3-AP is increasing and cross-block, of exactly three kinds
(x<y<z, z=2y−x, j = block of y):
 (a) blk x < j < blk z  (then blk z = j+1)           — always monotone;
 (b) blk x = j < blk z                                — monotone iff x ≺ y in T_j;
 (c) blk x < j = blk z                                — monotone iff y ≺ z in T_j.
In (b),(c) the relevant comparison is decided at the node of level v₂(z−y), and is "y's child
first/second". So #197 restricted to this family = choose χ and the node orientations so that
all (a)-edges and the oriented (b),(c)-edges are bichromatic.

Heuristic: if D_j is monochromatic, (a) pushes D_{j+1} towards the other colour, i.e. towards
alternating interval colourings; those are excluded by §8 (ratio ≥ 2, unconditionally). So solutions in this family must mix colours inside blocks.

## 5. Consequence of Kasel's Theorem 22 — CONDITIONAL (superseded by the unconditional §8)
Kasel: for M ≡ 0 (mod 8), no AP-free order of (M,2M] satisfies
t5 ≺ b5, t3 ≺ b6, t10 ≺ b3 (b_j = M+j, t_i = 2M−i).
These are exactly the guards from x = 15, 15, 16 (2b_j − t_i = 2j+i).
In ANY ω-enumeration, 15 and 16 have only finitely many predecessors, so for all large M the
whole of (M,2M] comes after them. Hence:
  if S is 3-permutable and 15,16 ∈ S, then S ⊇ (M,2M] for only finitely many M ≡ 0 (mod 8),
with no contiguity assumption on the order.

## 6. Interval-block family (LeSaulnier–Vijay generalisation) — negative findings
Blocks [a, ρa], next block at 2ρa; lower density (ρ−1)/(2ρ−1) (=1/4 at ρ=3/2).
* For ρ>3/2 the only cross-block APs have x in the top piece of the previous block, y in the
  bottom ε-part, z in the top piece of the current block.
* "Top piece first" ordering removes them, but forces (within the top piece) q>2p ⇒ q ≺ p
  together with AP-freeness, which is contradictory once the piece has ≥ 37 elements:
  10 ≺ 19 ≺ 36 ≺ 10.
* Adding a gap below the top piece removes that, but the lower density becomes
  (−2ρ²+4ρ−1)/(2ρ−1) < 1/4 for ρ > 3/2.
* SAT (finite, relaxed): contiguous orders UNSAT for ρ ≥ 1.55 at moderate block sizes;
  adjacent-block interleaving extends survival (ρ=1.6, W=2 SAT through 6 blocks, verified).



## 7. NEW: interval obstruction (proved; formalised in Lean)

Lemma (finite). A ≥ 2, B ≥ 6A−6: no AP-free order of [A,B] has n ≺ ⌈n/2⌉ for all n with ⌈n/2⌉ ≥ A.
Proof: ℓ = last element ⇒ ⌈ℓ/2⌉ < A (else ℓ ≺ ⌈ℓ/2⌉), so ℓ ≤ 2A−2. g = last element above ℓ ⇒
2g−ℓ > B (else 2g−ℓ, g, ℓ monotone), so g > (B+ℓ)/2 ⇒ ⌈g/2⌉ > ℓ, ⌈g/2⌉ ≥ A ⇒ g ≺ ⌈g/2⌉,
contradicting the choice of g.  (SAT sanity check: true threshold ≈ 3A for A ≤ 4, 2.4A at A = 16.)

Theorem A (unconditional). If u, u+1 ∈ S (S 3-permutable), every interval [P,Q] ⊆ S with
P ≥ u+2 and Q+5u ≥ 6P contains an element placed before u or u+1. Hence (only finitely many
elements precede u, u+1): **no 3-permutable set contains [P,6P] for infinitely many P.**
Guards: for z in the interval, (u or u+1, ⌈(z+u)/2⌉, z) is a 3-AP whose first term is placed first.
Lean: ~/erdos197_lean/Erdos197Lean/IntervalObstruction.lean (Mathlib; axioms propext,
Classical.choice, Quot.sound only), including the bridge from enumerations ℕ ≃ S.

Theorem B (NOW UNCONDITIONAL — see §8; originally derived from Kasel Thm 22, checked by SAT at M = 16..48, M ≡ 0 mod 8; and SAT shows
the guards are satisfiable for M ≢ 0 mod 8). For fixed K, no 3-permutable S contains infinitely
many intervals [P,Q] with Q ≥ 2P−K. Proof: translate Kasel's guards (15,16) to any u,u+1 ∈ S,
c = u−15, u ≥ K+29; choose M ≡ 0 (mod 8) in [P−c−1, (Q−c)/2] (length ≥ (u−13−K)/2 ≥ 8).
Consequences (unconditional via §8): complements of the LeSaulnier–Vijay set (gaps [q+1,2q−1]) and of
Geneson's 2/3 set (gaps [M_k,5M_k)) are not 3-permutable; every partition into alternating
intervals of ratio ≥ 2 fails (recovers Kasel's Thm 21 with K = 2).
Novelty: Kasel states neither the translation-general nor the arbitrary-S form (full PDF text checked).

What remains for #197: any solution has all long runs of each part with 2P − Q → ∞ (unconditional, §8),
i.e. ratio bounded below 2; guards for such runs come from elements x ≥ (2−ρ)P → ∞, so no
fixed finite core (like Kasel's) can refute it. Status of #197: still open.


## 8. Theorem B made UNCONDITIONAL (the doubling obstruction) — proved; formalised in Lean

Center lemma (= special case g = 2s, s ∈ {1,2}, of Kasel's Lemma 26 "Flood"; NOT new). ≺ AP-free on a set containing c−Ds, …, c+Ds (step s). If c ≺ c+s then c ≺ c±ds
for every odd d ≤ D (dually with ≻). Proof by induction on odd d: c−ds, c+ds lie on the same
side of c (else (c−ds, c, c+ds) is monotone). If both precede c, then the chain c−ds, c−ds+2s, …,
c+ds has d steps (odd). Its inner terms follow c (induction), so step 1 goes up and step d goes
down. But directions alternate along any AP (zigzag, classical), and d is odd: contradiction.

Four-guard lemma (finite). u,u+1,u+2,u+3 placed before all of [P,Q], P ≥ u+4, Q+u ≥ 2P+9 ⇒
contradiction.
 1. In the window m..m+5, m = ⌈(3P+2−u)/2⌉, alternation at steps 1 and 2 gives l ∈ [m,m+3] with
    l+1 ≺ l ≺ l+2. (Four consecutive elements do not suffice; six do.)
 2. b ∈ {P,P+1} with b ≢ l (mod 2). Guard x ∈ [u,u+3] with t = 2b−x ≡ l+2 (mod 4).
 3. Guard AP (x,b,t), x first ⇒ t ≺ b. Center lemma at l, step 1 (dual) ⇒ b ≺ l.
    Center lemma at l, step 2 ⇒ l ≺ t. So l ≺ t ≺ b ≺ l.
    Range conditions: 2l−b ≤ Q, t+a ≤ 2l, 2l−t ≤ Q, t ≤ Q, where a = 2P+1−b. All follow from
    3P+2 ≤ 2l+u ≤ 3P+9.
SAT check: no counterexample over 42 (u,P) cases with u ≤ 13. The true threshold is
Q = 2P−u+{0..4}, so the constant 9 is not sharp.

THEOREM (unconditional). For every K, no 3-permutable S ⊆ ℕ contains [P, 2P−K] for infinitely
many P. (Take u ≥ K+9 inside one such interval. Only finitely many elements precede u..u+3.)
Corollaries:
 * Kasel's main theorem (arXiv:2609.02939, Thm 21): neither half of the dyadic partition of
   {2,3,…} is 3-permutable, and neither is any superset of one (0 and 1 can go anywhere).
   Kasel's proof is by hand, via Theorem 22 and mod-8 flood analysis with guards 15 and 16 only.
   This proof is about a page and does not use Theorem 22.
 * The complement of the LeSaulnier–Vijay set (it contains [q+1, 2q−1]) is not 3-permutable.
 * In any solution of #197, for every K, eventually every [P, 2P−K] meets both parts.
Lean: ~/erdos197_lean/Erdos197Lean/DoublingObstruction.lean, ~270 lines, 0 sorry, axioms
[propext, Classical.choice, Quot.sound]. Contents: `zigzag`, `center`, `four_guard`,
`not_infinitely_many_near_double`, `..._of_enum`, `dyadic_partition_fails`.
Literature check (full PDF text, pdftotext): the zigzag is Kasel's Lemma 23 (classical), and
the center lemma is a special case of his Lemma 26 (Flood). Kasel uses only the fixed guards
15,16; that is why his core needs M ≡ 0 mod 8 (his Remark 30 calls the other residues open).
What appears new: (i) four CONSECUTIVE guards, which free the residue of t mod 4 and remove the
mod-8 lock; (ii) the general statement for arbitrary S with infinitely many [P,2P−K].
No broader literature search has been done beyond Kasel, LV, Geneson and Ho.
Limit of the method: fixed guards cannot reach below ratio 2, since 2b−x leaves the block.
#197 itself remains OPEN.
