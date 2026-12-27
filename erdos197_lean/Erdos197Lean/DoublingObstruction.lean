import Erdos197Lean.IntervalObstruction

/-!
# The doubling obstruction for 3-permutable sets (Erdős Problem #197)

Main theorem (`not_infinitely_many_near_double`): **for every fixed `K`, no 3-permutable set
`S ⊆ ℕ` contains the interval `[P, 2P - K]` for infinitely many `P`.**

Corollary (`dyadic_partition_fails`): neither half of the dyadic partition
`{2, 3, …} = ⋃_{j even} (2^j, 2^{j+1}] ⊔ ⋃_{j odd} (2^j, 2^{j+1}]` is 3-permutable, nor is any
superset of either half (so it does not matter which parts receive `0` and `1`). This recovers
the main theorem of W. Kasel (arXiv:2609.02939, Thm 21) by a different, much shorter argument
that does not use Kasel's Theorem 22 (the three-axiom core at scales `M ≡ 0 mod 8`).

## The proof

The two tools are Kasel's: the zigzag is his Lemma 23 (classical, going back to Folkman), and
the center lemma is the special case `g = 2s`, `s ∈ {1, 2}`, of his Lemma 26 (Flood). What is
new here is the four-guard argument. Using four *consecutive* guards lets us choose the residue
of `t` mod 4 freely, which sidesteps Kasel's mod-8 analysis. The result also applies to every
set containing infinitely many intervals `[P, 2P - K]`.

* **Zigzag**: along consecutive terms of any arithmetic progression, the order
  must alternate up/down (two consecutive "up" steps would be a monotone 3-AP).
* **Center lemma** (`center`): if `c ≺ c + s` then `c ≺ c ± d·s` for every odd `d` in range.
  Induction on `d`: `c - ds, c + ds` lie on the same side of `c` (else `(c-ds, c, c+ds)` is
  monotone); if both precede `c`, the chain `c - ds, c - ds + 2s, …, c + ds` has `d` (odd) steps,
  its first step goes up and its last goes down (by induction the inner terms follow `c`),
  contradicting the zigzag.
* **Four guards** (`four_guard`): suppose `u, u+1, u+2, u+3` all precede the interval `[P, Q]`,
  `P ≥ u + 4`, `Q + u ≥ 2P + 9`. A 6-term window in the middle contains `l` with
  `l + 1 ≺ l ≺ l + 2`. Pick `b ∈ {P, P+1}` of parity opposite to `l` and a guard `x` with
  `t := 2b - x ≡ l + 2 (mod 4)`. Then
  - guard AP `(x, b, t)` with `x` first: `t ≺ b`;
  - center lemma at `l`, step 1 (dual form): `b ≺ l`;
  - center lemma at `l`, step 2: `l ≺ t`;
  a cycle `l ≺ t ≺ b ≺ l`.
* Only finitely many elements precede the four guards, so a far-out interval `[P, 2P - K]`
  (with `u ≥ K + 9`) yields a contradiction.
-/

namespace Erdos197

/-- An integer-valued sequence on indices `0..N` with no monotone 3-AP of indices. -/
def APFreeSeq (g : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ i j k, i < j → j < k → k ≤ N → i + k = 2 * j →
    ¬ (g i < g j ∧ g j < g k) ∧ ¬ (g k < g j ∧ g j < g i)

/-- Injectivity on indices `0..N`. -/
def InjSeq (g : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ i j, i ≤ N → j ≤ N → i ≠ j → g i ≠ g j

/-- **Zigzag.** Along a chain with no monotone consecutive triple, directions alternate. -/
theorem zigzag (h : ℕ → ℤ) (L : ℕ)
    (hA : ∀ j, j + 2 ≤ L →
      ¬ (h j < h (j + 1) ∧ h (j + 1) < h (j + 2)) ∧ ¬ (h (j + 2) < h (j + 1) ∧ h (j + 1) < h j))
    (hI : ∀ j, j + 1 ≤ L → h j ≠ h (j + 1)) (h0 : h 0 < h 1) :
    ∀ j, j + 1 ≤ L → (j % 2 = 0 → h j < h (j + 1)) ∧ (j % 2 = 1 → h (j + 1) < h j) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨fun _ => h0, fun hc => by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨ih0, ih1⟩ := ih (by omega)
    have hA' := hA j (by omega)
    have hI' := hI (j + 1) hj
    rw [show j + 2 = j + 1 + 1 from rfl] at hA'
    constructor
    · intro hpar
      have := ih1 (by omega)
      omega
    · intro hpar
      have := ih0 (by omega)
      omega

/-- **Center lemma.** In an AP-free sequence, if `c` precedes `c + 1` then `c` precedes
`c + d` and `c - d` for every odd `d` with `c ± d` in range. -/
theorem center (g : ℕ → ℤ) (N : ℕ) (hA : APFreeSeq g N) (hI : InjSeq g N) (c : ℕ)
    (h1 : g c < g (c + 1)) :
    ∀ d, d % 2 = 1 → d ≤ c → c + d ≤ N → g c < g (c + d) ∧ g c < g (c - d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro hodd hl hr
  have hmid := hA (c - d) c (c + d) (by omega) (by omega) hr (by omega)
  have hne1 := hI c (c + d) (by omega) hr (by omega)
  have hne2 := hI c (c - d) (by omega) (by omega) (by omega)
  by_cases hd1 : d = 1
  · subst hd1
    exact ⟨h1, by omega⟩
  · by_contra hcon
    have hboth : g (c + d) < g c ∧ g (c - d) < g c := by omega
    obtain ⟨ihr, ihl⟩ := ih (d - 2) (by omega) (by omega) (by omega) (by omega)
    have hz := zigzag (fun j => g (c - d + 2 * j)) d
      (fun j hj => hA (c - d + 2 * j) (c - d + 2 * (j + 1)) (c - d + 2 * (j + 2))
        (by omega) (by omega) (by omega) (by omega))
      (fun j hj => hI (c - d + 2 * j) (c - d + 2 * (j + 1)) (by omega) (by omega) (by omega))
      (by
        show g (c - d + 2 * 0) < g (c - d + 2 * 1)
        rw [show c - d + 2 * 0 = c - d by omega, show c - d + 2 * 1 = c - (d - 2) by omega]
        omega)
    have hlast := (hz (d - 1) (by omega)).1 (by omega)
    beta_reduce at hlast
    rw [show c - d + 2 * (d - 1) = c + (d - 2) by omega,
      show c - d + 2 * (d - 1 + 1) = c + d by omega] at hlast
    omega

/-- **Four-guard obstruction (finite form).** If `u, u+1, u+2, u+3 ∈ S` are all placed before
every element of an interval `[P, Q] ⊆ S` with `P ≥ u + 4` and `Q + u ≥ 2P + 9`, then the
placement has a monotone 3-AP. -/
theorem four_guard (S : Set ℕ) (pos : ℕ → ℕ) (hinj : Set.InjOn pos S) (hAP : NoMonoAP S pos)
    (u P Q : ℕ) (hu : ∀ i, i ≤ 3 → u + i ∈ S) (hP : u + 4 ≤ P) (hQ : 2 * P + 9 ≤ Q + u)
    (hI : ∀ n, P ≤ n → n ≤ Q → n ∈ S)
    (hafter : ∀ n, P ≤ n → n ≤ Q → ∀ i, i ≤ 3 → pos (u + i) < pos n) : False := by
  have inj : ∀ x y, P ≤ x → x ≤ Q → P ≤ y → y ≤ Q → x ≠ y → pos x ≠ pos y :=
    fun x y hx1 hx2 hy1 hy2 hxy h => hxy (hinj (hI x hx1 hx2) (hI y hy1 hy2) h)
  have ap : ∀ x y z, P ≤ x → z ≤ Q → x < y → y < z → x + z = 2 * y →
      ¬ (pos x < pos y ∧ pos y < pos z) ∧ ¬ (pos z < pos y ∧ pos y < pos x) :=
    fun x y z hx hz hxy hyz hs => hAP x y z (hI x hx (by omega)) (hI y (by omega) (by omega))
      (hI z (by omega) hz) hxy hyz hs
  -- Step 1: a middle element `l` with `l + 1 ≺ l ≺ l + 2`.
  obtain ⟨l, hl1, hl2, hla, hlb⟩ : ∃ l, 3 * P + 2 ≤ 2 * l + u ∧ 2 * l + u ≤ 3 * P + 9 ∧
      pos (l + 1) < pos l ∧ pos l < pos (l + 2) := by
    obtain ⟨m, hm1, hm2⟩ : ∃ m, 3 * P + 2 ≤ 2 * m + u ∧ 2 * m + u ≤ 3 * P + 3 :=
      ⟨(3 * P + 3 - u) / 2, by omega, by omega⟩
    have a0 := ap m (m + 1) (m + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have a1 := ap (m + 1) (m + 2) (m + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
    have a2 := ap (m + 2) (m + 3) (m + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
    have b0 := ap m (m + 2) (m + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
    have b1 := ap (m + 1) (m + 3) (m + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
    have i01 := inj m (m + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have i12 := inj (m + 1) (m + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have i23 := inj (m + 2) (m + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
    have i34 := inj (m + 3) (m + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
    have i02 := inj m (m + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    have i24 := inj (m + 2) (m + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
    have i13 := inj (m + 1) (m + 3) (by omega) (by omega) (by omega) (by omega) (by omega)
    have i35 := inj (m + 3) (m + 5) (by omega) (by omega) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_gt_of_ne i01 with h | h
    · by_cases hc : pos (m + 1) < pos (m + 3)
      · exact ⟨m + 1, by omega, by omega, by change pos (m + 2) < pos (m + 1); omega,
          by change pos (m + 1) < pos (m + 3); omega⟩
      · exact ⟨m + 3, by omega, by omega, by change pos (m + 4) < pos (m + 3); omega,
          by change pos (m + 3) < pos (m + 5); omega⟩
    · by_cases hc : pos m < pos (m + 2)
      · exact ⟨m, by omega, by omega, h, hc⟩
      · exact ⟨m + 2, by omega, by omega, by change pos (m + 3) < pos (m + 2); omega,
          by change pos (m + 2) < pos (m + 4); omega⟩
  -- Step 2: `b ∈ {P, P+1}` of parity opposite to `l`; `a` the other one.
  obtain ⟨b, hb1, hb2, hbl⟩ : ∃ b, P ≤ b ∧ b ≤ P + 1 ∧ (b + l) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (P + l) with h | h
    · exact ⟨P + 1, by omega, by omega, by omega⟩
    · exact ⟨P, by omega, by omega, h⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * P + 1 - b := ⟨_, rfl⟩
  -- Step 3: a guard `x = u + r` with `t = 2b - x ≡ l + 2 (mod 4)`; the guard forces `t ≺ b`.
  obtain ⟨r, hr, t, htdef, ht⟩ : ∃ r, r ≤ 3 ∧ ∃ t, t = 2 * b - (u + r) ∧ t % 4 = (l + 2) % 4 :=
    ⟨(2 * b + 3 * u + 3 * l + 2) % 4, by omega, _, rfl, by omega⟩
  have hg := hAP (u + r) b t (hu r hr) (hI b (by omega) (by omega)) (hI t (by omega) (by omega))
    (by omega) (by omega) (by omega)
  have hxb := hafter b (by omega) (by omega) r hr
  have hbt := inj b t (by omega) (by omega) (by omega) (by omega) (by omega)
  have guard : pos t < pos b := by omega
  -- Step 4: center lemma at `l` with step 1, in dual form: `b ≺ l`.
  have A1 : APFreeSeq (fun i => -((pos (P + i) : ℕ) : ℤ)) (Q - P) := by
    intro i j k hij hjk hk hs
    have := ap (P + i) (P + j) (P + k) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only
    omega
  have I1 : InjSeq (fun i => -((pos (P + i) : ℕ) : ℤ)) (Q - P) := by
    intro i j hi hj hij
    have := inj (P + i) (P + j) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only
    omega
  have hbl' : pos b < pos l := by
    have h1 : (fun i => -((pos (P + i) : ℕ) : ℤ)) (l - P)
        < (fun i => -((pos (P + i) : ℕ) : ℤ)) (l - P + 1) := by
      dsimp only
      rw [show P + (l - P) = l by omega, show P + (l - P + 1) = l + 1 by omega]
      omega
    have := (center _ (Q - P) A1 I1 (l - P) h1 (l - b) (by omega) (by omega) (by omega)).2
    rw [show P + (l - P) = l by omega, show P + (l - P - (l - b)) = b by omega] at this
    omega
  -- Step 5: center lemma at `l` with step 2: `l ≺ t`.
  have A2 : APFreeSeq (fun i => ((pos (a + 2 * i) : ℕ) : ℤ)) ((Q - a) / 2) := by
    intro i j k hij hjk hk hs
    have := ap (a + 2 * i) (a + 2 * j) (a + 2 * k) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    dsimp only
    omega
  have I2 : InjSeq (fun i => ((pos (a + 2 * i) : ℕ) : ℤ)) ((Q - a) / 2) := by
    intro i j hi hj hij
    have := inj (a + 2 * i) (a + 2 * j) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only
    omega
  have hlt : pos l < pos t := by
    have h1 : (fun i => ((pos (a + 2 * i) : ℕ) : ℤ)) ((l - a) / 2)
        < (fun i => ((pos (a + 2 * i) : ℕ) : ℤ)) ((l - a) / 2 + 1) := by
      dsimp only
      rw [show a + 2 * ((l - a) / 2) = l by omega,
        show a + 2 * ((l - a) / 2 + 1) = l + 2 by omega]
      omega
    have C := center _ ((Q - a) / 2) A2 I2 ((l - a) / 2) h1
    rcases Nat.lt_or_gt_of_ne (show t ≠ l by omega) with htl | htl
    · have := (C ((l - t) / 2) (by omega) (by omega) (by omega)).2
      rw [show a + 2 * ((l - a) / 2) = l by omega,
        show a + 2 * ((l - a) / 2 - (l - t) / 2) = t by omega] at this
      omega
    · have := (C ((t - l) / 2) (by omega) (by omega) (by omega)).1
      rw [show a + 2 * ((l - a) / 2) = l by omega,
        show a + 2 * ((l - a) / 2 + (t - l) / 2) = t by omega] at this
      omega
  -- Step 6: the cycle `l ≺ t ≺ b ≺ l`.
  omega

/-- **Main theorem.** For every `K`, no 3-permutable set contains `[P, 2P - K]` for
infinitely many `P`. -/
theorem not_infinitely_many_near_double (S : Set ℕ) (hS : Permutable3 S) (K : ℕ) :
    ¬ ∀ N, ∃ P, N ≤ P ∧ ∀ n, P ≤ n → n + K ≤ 2 * P → n ∈ S := by
  intro h
  obtain ⟨pos, hinj, hAP⟩ := hS
  obtain ⟨u, hu0, hu⟩ := h (K + 9)
  have hu' : ∀ i, i ≤ 3 → u + i ∈ S := fun i hi => hu (u + i) (by omega) (by omega)
  -- Only finitely many elements are placed before one of the four guards.
  have hfin : (⋃ i ∈ Set.Iic 3, S ∩ pos ⁻¹' Set.Iio (pos (u + i))).Finite := by
    refine (Set.finite_Iic 3).biUnion fun i _ => ?_
    apply Set.Finite.of_finite_image (f := pos)
    · exact (Set.finite_Iio _).subset (by rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx)
    · exact hinj.mono Set.inter_subset_left
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨P, hP, hPS⟩ := h (B + u + 5)
  refine four_guard S pos hinj hAP u P (2 * P - K) hu' (by omega) (by omega)
    (fun n h1 h2 => hPS n h1 (by omega)) ?_
  intro n h1 h2 i hi
  have hnS : n ∈ S := hPS n h1 (by omega)
  have hne : pos (u + i) ≠ pos n := fun he => by
    have := hinj (hu' i hi) hnS he
    omega
  by_contra hlt
  have hmem : n ∈ ⋃ i ∈ Set.Iic 3, S ∩ pos ⁻¹' Set.Iio (pos (u + i)) :=
    Set.mem_iUnion₂.mpr ⟨i, Set.mem_Iic.mpr hi, hnS, by
      simp only [Set.mem_preimage, Set.mem_Iio]; omega⟩
  have := hB hmem
  omega

/-- The same, stated for enumerations `ℕ ≃ S` (the formulation used for Erdős #197). -/
theorem not_infinitely_many_near_double_of_enum (S : Set ℕ) (f : ℕ ≃ S)
    (hf : SeqNoMonoAP (fun i => (f i : ℕ))) (K : ℕ) :
    ¬ ∀ N, ∃ P, N ≤ P ∧ ∀ n, P ≤ n → n + K ≤ 2 * P → n ∈ S :=
  not_infinitely_many_near_double S (permutable3_of_enum S f hf) K

/-- The dyadic half `⋃_{j ≡ r (mod 2)} (2^j, 2^{j+1}]`. Kasel's `S_A` is `dyadicHalf 1`. -/
def dyadicHalf (r : ℕ) : Set ℕ := {n | ∃ j, j % 2 = r ∧ 2 ^ j < n ∧ n ≤ 2 ^ (j + 1)}

/-- No superset of a dyadic half is 3-permutable. (In particular `0` and `1` may be added to
either half without changing the conclusion.) -/
theorem not_permutable_of_dyadicHalf_subset (r : ℕ) (hr : r < 2) (S : Set ℕ)
    (hS : dyadicHalf r ⊆ S) : ¬ Permutable3 S := by
  intro hP
  apply not_infinitely_many_near_double S hP 2
  intro N
  have hlt : 2 * N + r < 2 ^ (2 * N + r) := Nat.lt_two_pow_self
  refine ⟨2 ^ (2 * N + r) + 1, by omega, fun n h1 h2 => hS ?_⟩
  refine ⟨2 * N + r, by omega, by omega, ?_⟩
  rw [pow_succ]
  omega

/-- **The dyadic partition fails** (Kasel, arXiv:2609.02939, Thm 21, reproved here):
neither half of `{2, 3, …} = ⋃_{j even} (2^j, 2^{j+1}] ⊔ ⋃_{j odd} (2^j, 2^{j+1}]` is
3-permutable (see `not_permutable_of_dyadicHalf_subset` for supersets containing `0`, `1`). -/
theorem dyadic_partition_fails :
    ¬ Permutable3 (dyadicHalf 0) ∧ ¬ Permutable3 (dyadicHalf 1) :=
  ⟨not_permutable_of_dyadicHalf_subset 0 (by norm_num) _ le_rfl,
    not_permutable_of_dyadicHalf_subset 1 (by norm_num) _ le_rfl⟩

end Erdos197

#print axioms Erdos197.not_infinitely_many_near_double_of_enum
#print axioms Erdos197.dyadic_partition_fails
