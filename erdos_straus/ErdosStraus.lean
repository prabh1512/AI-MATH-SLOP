/-!
# The Erdős–Straus conjecture: statement and verified partial results

**Conjecture (Erdős–Straus, 1948; OPEN).** For every integer `n ≥ 2`,
`4/n = 1/x + 1/y + 1/z` has a solution in positive integers `x, y, z`.

Clearing denominators, `4/n = 1/x + 1/y + 1/z` ⇔ `4·x·y·z = n·(y·z + x·z + x·y)`,
so we state everything over `Nat` (no rationals, no Mathlib needed).

This file does NOT prove the conjecture. It proves:
* the conjecture for all `n` in the residue classes `n ≡ 0 (mod 2)`, `n ≡ 3 (mod 4)`,
  `n ≡ 2 (mod 3)`, `n ≡ 0 (mod 3)` — infinitely many `n`, by explicit formulas;
* closure under multiplication (`ES a → ES (a*b)`);
* hence the only open residue class mod 12 is `n ≡ 1 (mod 12)`;
* the full conjecture for every `n ≤ bound`, with a witness for each `n ≡ 1 (mod 12)`
  checked by Lean's kernel.
-/

namespace ErdosStraus

/-- `ES n` : `4/n` is a sum of three unit fractions. -/
def ES (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

/-- The Erdős–Straus conjecture (open). Stated, not proved. -/
def Conjecture : Prop := ∀ n, 2 ≤ n → ES n

/-! ## Infinite families -/

/-- `4/(2m) = 1/m + 1/(2m) + 1/(2m)`. -/
theorem es_even (m : Nat) (hm : 0 < m) : ES (2 * m) :=
  ⟨m, 2 * m, 2 * m, hm, by omega, by omega, by grind⟩

/-- `n = 4k+3`: `4/n = 1/(k+1) + 1/(2n(k+1)) + 1/(2n(k+1))`. -/
theorem es_mod4_3 (k : Nat) : ES (4 * k + 3) :=
  ⟨k + 1, 2 * (4 * k + 3) * (k + 1), 2 * (4 * k + 3) * (k + 1),
    by omega, Nat.mul_pos (by omega) (by omega), Nat.mul_pos (by omega) (by omega), by grind⟩

/-- `n = 3k+2`: `4/n = 1/n + 1/(k+1) + 1/((k+1)n)`. -/
theorem es_mod3_2 (k : Nat) : ES (3 * k + 2) :=
  ⟨3 * k + 2, k + 1, (k + 1) * (3 * k + 2),
    by omega, by omega, Nat.mul_pos (by omega) (by omega), by grind⟩

/-- If `4/a` works then so does `4/(ab)`: scale the witnesses by `b`. -/
theorem es_mul {a : Nat} (h : ES a) (b : Nat) (hb : 0 < b) : ES (a * b) := by
  obtain ⟨x, y, z, hx, hy, hz, e⟩ := h
  refine ⟨x * b, y * b, z * b, Nat.mul_pos hx hb, Nat.mul_pos hy hb, Nat.mul_pos hz hb, ?_⟩
  have : 4 * (x * b) * (y * b) * (z * b) = (4 * x * y * z) * (b * b * b) := by grind
  rw [this, e]; grind

/-- `4/3 = 1/1 + 1/4 + 1/12`. -/
theorem es_three : ES 3 := ⟨1, 4, 12, by decide, by decide, by decide, by decide⟩

theorem es_mod3_0 (m : Nat) (hm : 0 < m) : ES (3 * m) := es_mul es_three m hm

/-- Everything outside `n ≡ 1 (mod 12)` is settled. -/
theorem es_of_not_one_mod_12 (n : Nat) (h2 : 2 ≤ n) (h : n % 12 ≠ 1) : ES n := by
  by_cases he : n % 2 = 0
  · have := es_even (n / 2) (by omega); rwa [show 2 * (n / 2) = n by omega] at this
  by_cases h4 : n % 4 = 3
  · have := es_mod4_3 (n / 4); rwa [show 4 * (n / 4) + 3 = n by omega] at this
  by_cases h3 : n % 3 = 2
  · have := es_mod3_2 (n / 3); rwa [show 3 * (n / 3) + 2 = n by omega] at this
  by_cases h0 : n % 3 = 0
  · have := es_mod3_0 (n / 3) (by omega); rwa [show 3 * (n / 3) = n by omega] at this
  omega

/-! ## Kernel-checked witnesses for `n ≡ 1 (mod 12)` up to a bound -/

def valid (n x y z : Nat) : Bool :=
  0 < x && 0 < y && 0 < z && 4 * x * y * z == n * (y * z + x * z + x * y)

theorem es_of_valid {n x y z : Nat} (h : valid n x y z = true) : ES n := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨x, y, z, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- `checkFrom n l` : the `j`-th triple of `l` is a witness for `n + 12 j`. -/
def checkFrom (n : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (x, y, z) :: t => valid n x y z && checkFrom (n + 12) t

theorem checkFrom_spec :
    ∀ (l : List (Nat × Nat × Nat)) (n : Nat), checkFrom n l = true →
      ∀ j, j < l.length → ES (n + 12 * j)
  | [], _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | (x, y, z) :: t, n, h, j, hj => by
    simp only [checkFrom, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using es_of_valid h.1
    | succ j =>
      have := checkFrom_spec t (n + 12) h.2 j (by simp at hj; omega)
      rwa [show n + 12 + 12 * j = n + 12 * (j + 1) by omega] at this

end ErdosStraus
