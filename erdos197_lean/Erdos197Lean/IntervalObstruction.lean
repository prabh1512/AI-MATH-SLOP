import Mathlib

/-!
# An interval obstruction for 3-permutable sets (Erdős Problem #197 context)

A set `S ⊆ ℕ` is *3-permutable* if it can be enumerated (order type ω) with no monotone
3-term arithmetic progression. Erdős Problem #197 asks whether ℕ splits into two such sets.

Main result (`not_infinitely_many_6P`): **no 3-permutable set contains the interval
`[P, 6P]` for infinitely many `P`.** Quantitatively (`interval_obstruction`): if `u, u+1 ∈ S`,
then every interval `[P, Q] ⊆ S` with `P ≥ u + 2` and `Q + 5u ≥ 6P` contains an element
placed before `u` or before `u + 1`.

We encode an enumeration by its inverse, a position function `pos` injective on `S`;
`permutable3_of_enum` shows every enumeration `ℕ ≃ S` without monotone 3-APs gives one.
-/

namespace Erdos197

/-- No 3-AP `x < y < z` of `S` has `y` placed strictly between `x` and `z`. -/
def NoMonoAP (S : Set ℕ) (pos : ℕ → ℕ) : Prop :=
  ∀ x y z, x ∈ S → y ∈ S → z ∈ S → x < y → y < z → x + z = 2 * y →
    ¬ (pos x < pos y ∧ pos y < pos z) ∧ ¬ (pos z < pos y ∧ pos y < pos x)

/-- `S` admits an injective placement with no monotone 3-AP. -/
def Permutable3 (S : Set ℕ) : Prop :=
  ∃ pos : ℕ → ℕ, Set.InjOn pos S ∧ NoMonoAP S pos

/-- A sequence has no monotone 3-term arithmetic progression. -/
def SeqNoMonoAP (a : ℕ → ℕ) : Prop :=
  ∀ i j k, i < j → j < k → a i + a k = 2 * a j →
    ¬ (a i < a j ∧ a j < a k) ∧ ¬ (a j < a i ∧ a k < a j)

/-- The standard notion (an enumeration `ℕ ≃ S` with no monotone 3-AP) implies ours. -/
theorem permutable3_of_enum (S : Set ℕ) (f : ℕ ≃ S)
    (hf : SeqNoMonoAP (fun i => (f i : ℕ))) : Permutable3 S := by
  classical
  let pos : ℕ → ℕ := fun n => if h : n ∈ S then f.symm ⟨n, h⟩ else 0
  have hpos : ∀ n (h : n ∈ S), pos n = f.symm ⟨n, h⟩ := fun n h => by simp [pos, h]
  have hval : ∀ n (h : n ∈ S), ((f (pos n)) : ℕ) = n := fun n h => by simp [hpos n h]
  refine ⟨pos, ?_, ?_⟩
  · intro x hx y hy hxy
    have := hval x hx
    rw [hxy, hval y hy] at this
    exact this.symm
  · intro x y z hx hy hz hxy hyz hsum
    constructor
    · rintro ⟨h1, h2⟩
      have := hf (pos x) (pos y) (pos z) h1 h2
        (by simp only [hval x hx, hval y hy, hval z hz]; exact hsum)
      simp only [hval x hx, hval y hy, hval z hz] at this
      exact this.1 ⟨hxy, hyz⟩
    · rintro ⟨h1, h2⟩
      have := hf (pos z) (pos y) (pos x) h1 h2
        (by simp only [hval x hx, hval y hy, hval z hz]; omega)
      simp only [hval x hx, hval y hy, hval z hz] at this
      exact this.2 ⟨hyz, hxy⟩

/-- **Key theorem.** If `u, u+1 ∈ S`, any interval `[P, Q] ⊆ S` with `P ≥ u+2` and
`Q + 5u ≥ 6P` contains an element placed before `u` or before `u+1`. -/
theorem interval_obstruction (S : Set ℕ) (pos : ℕ → ℕ) (hinj : Set.InjOn pos S)
    (hAP : NoMonoAP S pos) (u P Q : ℕ) (hu : u ∈ S) (hu1 : u + 1 ∈ S)
    (hP : u + 2 ≤ P) (hQ : 6 * P ≤ Q + 5 * u) (hI : ∀ n, P ≤ n → n ≤ Q → n ∈ S) :
    ∃ n, P ≤ n ∧ n ≤ Q ∧ (pos n < pos u ∨ pos n < pos (u + 1)) := by
  by_contra hcon
  push Not at hcon
  -- every element of `[P, Q]` is placed after both `u` and `u + 1`
  have hafter : ∀ n, P ≤ n → n ≤ Q → pos u < pos n ∧ pos (u + 1) < pos n := by
    intro n h1 h2
    obtain ⟨a, b⟩ := hcon n h1 h2
    have hnS := hI n h1 h2
    refine ⟨lt_of_le_of_ne a ?_, lt_of_le_of_ne b ?_⟩
    · intro h; have := hinj hu hnS h; omega
    · intro h; have := hinj hu1 hnS h; omega
  -- guard: `n` is placed before `c = ⌈(n+u)/2⌉`, because `(x, c, n)` is a 3-AP with `x ∈ {u, u+1}`
  have guard : ∀ n, P ≤ n → n ≤ Q → P ≤ (n + u + 1) / 2 → (n + u + 1) / 2 < n →
      pos n < pos ((n + u + 1) / 2) := by
    intro n h1 h2 h3 h4
    have hcS : (n + u + 1) / 2 ∈ S := hI _ h3 (by omega)
    have hnS : n ∈ S := hI n h1 h2
    have key : ∃ x, x ∈ S ∧ x < (n + u + 1) / 2 ∧ x + n = 2 * ((n + u + 1) / 2) ∧
        pos x < pos ((n + u + 1) / 2) := by
      rcases Nat.mod_two_eq_zero_or_one (n + u) with he | ho
      · exact ⟨u, hu, by omega, by omega, (hafter _ h3 (by omega)).1⟩
      · exact ⟨u + 1, hu1, by omega, by omega, (hafter _ h3 (by omega)).2⟩
    obtain ⟨x, hxS, hxc, hsum, hpx⟩ := key
    have h := (hAP x _ n hxS hcS hnS hxc h4 hsum).1
    have hle : pos n ≤ pos ((n + u + 1) / 2) := by
      by_contra hlt; push Not at hlt; exact h ⟨hpx, hlt⟩
    have hne : pos n ≠ pos ((n + u + 1) / 2) := by
      intro heq; have := hinj hnS hcS heq; omega
    exact lt_of_le_of_ne hle hne
  -- ℓ: the last-placed element of `[P, Q]`
  have hIne : (Finset.Icc P Q).Nonempty := ⟨P, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
  obtain ⟨l, hl, hlmax⟩ := Finset.exists_max_image (Finset.Icc P Q) pos hIne
  rw [Finset.mem_Icc] at hl
  -- step 1: ⌈(ℓ+u)/2⌉ < P, i.e. ℓ is near the bottom
  have hl1 : (l + u + 1) / 2 < P := by
    by_contra h; push Not at h
    have h5 := guard l hl.1 hl.2 h (by omega)
    have h6 := hlmax ((l + u + 1) / 2) (Finset.mem_Icc.mpr ⟨h, by omega⟩)
    omega
  -- g: the last-placed element above ℓ
  have hUne : (Finset.Ioc l Q).Nonempty := ⟨Q, Finset.mem_Ioc.mpr ⟨by omega, le_refl _⟩⟩
  obtain ⟨g, hg, hgmax⟩ := Finset.exists_max_image (Finset.Ioc l Q) pos hUne
  rw [Finset.mem_Ioc] at hg
  have hlS := hI l hl.1 hl.2
  have hgS := hI g (by omega) hg.2
  -- step 2: the reflection 2g - ℓ lies beyond Q (else ℓ, g, 2g-ℓ is monotone)
  have hg3 : Q < 2 * g - l := by
    by_contra h; push Not at h
    have hzS := hI (2 * g - l) (by omega) h
    have h1 := hgmax (2 * g - l) (Finset.mem_Ioc.mpr ⟨by omega, h⟩)
    have h2 := hlmax g (Finset.mem_Icc.mpr ⟨by omega, hg.2⟩)
    have hne1 : pos (2 * g - l) ≠ pos g := fun e => by have := hinj hzS hgS e; omega
    have hne2 : pos g ≠ pos l := fun e => by have := hinj hgS hlS e; omega
    exact (hAP l g (2 * g - l) hlS hgS hzS (by omega) (by omega) (by omega)).2
      ⟨lt_of_le_of_ne h1 hne1, lt_of_le_of_ne h2 hne2⟩
  -- step 3: ⌈(g+u)/2⌉ lies above ℓ, and the guard puts it after g: contradiction
  have h7 := hgmax ((g + u + 1) / 2) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  have h8 := guard g (by omega) hg.2 (by omega) (by omega)
  omega

/-- Only finitely many elements precede `u` or `u + 1`, so far enough out no interval
`[P, Q]` with `Q + 5u ≥ 6P` fits inside `S`. -/
theorem eventually_no_long_interval (S : Set ℕ) (pos : ℕ → ℕ) (hinj : Set.InjOn pos S)
    (hAP : NoMonoAP S pos) (u : ℕ) (hu : u ∈ S) (hu1 : u + 1 ∈ S) :
    ∃ P0, ∀ P Q, P0 ≤ P → 6 * P ≤ Q + 5 * u → ¬ (∀ n, P ≤ n → n ≤ Q → n ∈ S) := by
  have hfin : (S ∩ pos ⁻¹' Set.Iio (max (pos u) (pos (u + 1)))).Finite := by
    apply Set.Finite.of_finite_image (f := pos)
    · exact (Set.finite_Iio _).subset (by rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx)
    · exact hinj.mono Set.inter_subset_left
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨max (B + 1) (u + 2), fun P Q hP0 hQ hI => ?_⟩
  obtain ⟨n, h1, h2, h3⟩ :=
    interval_obstruction S pos hinj hAP u P Q hu hu1 (by omega) hQ hI
  have hn : n ∈ S ∩ pos ⁻¹' Set.Iio (max (pos u) (pos (u + 1))) := by
    refine ⟨hI n h1 h2, ?_⟩
    simp only [Set.mem_preimage, Set.mem_Iio]
    omega
  have := hB hn
  omega

/-- **Corollary.** No 3-permutable set contains the interval `[P, 6P]` for infinitely many `P`. -/
theorem not_infinitely_many_6P (S : Set ℕ) (hS : Permutable3 S) :
    ¬ ∀ N, ∃ P, N ≤ P ∧ ∀ n, P ≤ n → n ≤ 6 * P → n ∈ S := by
  intro h
  obtain ⟨pos, hinj, hAP⟩ := hS
  obtain ⟨u, hu0, hu⟩ := h 1
  obtain ⟨P0, hP0⟩ := eventually_no_long_interval S pos hinj hAP u
    (hu u le_rfl (by omega)) (hu (u + 1) (by omega) (by omega))
  obtain ⟨P, hP, hPS⟩ := h P0
  exact hP0 P (6 * P) hP (by omega) hPS

/-- The same, stated for enumerations `ℕ ≃ S` (the formulation used for Erdős #197). -/
theorem not_infinitely_many_6P_of_enum (S : Set ℕ) (f : ℕ ≃ S)
    (hf : SeqNoMonoAP (fun i => (f i : ℕ))) :
    ¬ ∀ N, ∃ P, N ≤ P ∧ ∀ n, P ≤ n → n ≤ 6 * P → n ∈ S :=
  not_infinitely_many_6P S (permutable3_of_enum S f hf)

end Erdos197

#print axioms Erdos197.not_infinitely_many_6P_of_enum
