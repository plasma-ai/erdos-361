module

public import Erdos361.Exact.HalfExact
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# The ramp comparisons at 61/140 and 37/84

At each cutoff the first and last numerators have opposite
nonzero residues, as do the next pair and so on. Each such
pair loses exactly one to rounding.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The strict progressions of labels zero through l for p - 1 dividing n. -/
def finalRampCount (p l M n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (l + 1), (M - i * (n / (p - 1))) / p

private theorem final_floor_pair {p w : ℕ} (hp : Nat.Prime p) (hw : ¬ p ∣ w)
    (a b k : ℕ) (hs : a + b = p * k) (ha : ¬ p ∣ a) :
    a * w / p + b * w / p + 1 = k * w := by
  have heq : a * w + b * w = p * (k * w) := by rw [← Nat.add_mul, hs, Nat.mul_assoc]
  have h : p ≤ a * w % p + b * w % p := by
    by_contra! h
    have hz : (a * w + b * w) % p = 0 := by rw [heq, Nat.mul_mod_right]
    rw [Nat.add_mod, Nat.mod_eq_of_lt h] at hz
    have hd : p ∣ a * w := Nat.dvd_of_mod_eq_zero (by omega)
    exact hw ((hp.dvd_mul.mp hd).resolve_left ha)
  rw [← Nat.add_div_eq_of_le_mod_add_mod h hp.pos, heq, Nat.mul_div_cancel_left _ hp.pos]

/-- At 61/140 the middle numerator below is divisible by eleven. -/
theorem final_eleven_floors {n : ℕ} (h420 : 420 ∣ n) (h11 : ¬ 11 ∣ n) :
    finalRampCount 11 4 (61 * n / 140) n + 2 = 3 * n / 28 ∧
      finalRampCount 11 5 (79 * n / 140) n + 3 = n / 2 - 61 * n / 140 + 3 * n / 28 := by
  obtain ⟨w, rfl⟩ := h420
  have hw : ¬ 11 ∣ w := fun h => h11 (dvd_mul_of_dvd_right h _)
  have pair := final_floor_pair (by decide : Nat.Prime 11) hw
  rw [show 61 * (420 * w) / 140 = 183 * w by omega,
    show 79 * (420 * w) / 140 = 237 * w by omega]
  norm_num [finalRampCount, Finset.sum_range_succ, show 420 * w / 10 = 42 * w by omega,
    ← Nat.mul_assoc, ← Nat.sub_mul]
  constructor
  · have h₁ := pair 183 15 18 (by decide) (by decide)
    have h₂ := pair 141 57 18 (by decide) (by decide)
    omega
  · have h₁ := pair 237 27 24 (by decide) (by decide)
    have h₂ := pair 195 69 24 (by decide) (by decide)
    have h₃ := pair 153 111 24 (by decide) (by decide)
    omega

/-- At 37/84 the middle numerator above is divisible by thirteen. -/
theorem final_thirteen_floors {n : ℕ} (h4620 : 4620 ∣ n) (h13 : ¬ 13 ∣ n) :
    finalRampCount 13 5 (37 * n / 84) n + 3 = 3 * n / 28 ∧
      finalRampCount 13 6 (47 * n / 84) n + 3 = n / 6 := by
  obtain ⟨w, rfl⟩ := h4620
  have hw : ¬ 13 ∣ w := fun h => h13 (dvd_mul_of_dvd_right h _)
  have pair := final_floor_pair (by decide : Nat.Prime 13) hw
  rw [show 37 * (4620 * w) / 84 = 2035 * w by omega,
    show 47 * (4620 * w) / 84 = 2585 * w by omega]
  norm_num [finalRampCount, Finset.sum_range_succ, show 4620 * w / 12 = 385 * w by omega,
    ← Nat.mul_assoc, ← Nat.sub_mul]
  constructor
  · have h₁ := pair 2035 110 165 (by decide) (by decide)
    have h₂ := pair 1650 495 165 (by decide) (by decide)
    have h₃ := pair 1265 880 165 (by decide) (by decide)
    omega
  · have h₁ := pair 2585 275 220 (by decide) (by decide)
    have h₂ := pair 2200 660 220 (by decide) (by decide)
    have h₃ := pair 1815 1045 220 (by decide) (by decide)
    omega

/-- The partitions 4422, 5331 and 5421 bound the five active labels. -/
theorem final_thirteen_gain {e : ℕ → ℤ}
    (h4422 : 2 * e 4 + 2 * e 2 ≤ 5) (h5331 : e 5 + 2 * e 3 + e 1 ≤ 4)
    (h5421 : e 5 + e 4 + e 2 + e 1 ≤ 3) :
    e 1 + e 2 + e 3 + e 4 + e 5 ≤ 4 := by
  omega

/-- Above the switch use each label four times in seven partitions. -/
theorem final_thirteen_gain_high {e : ℕ → ℤ}
    (h156 : e 1 + e 5 + e 6 ≤ 2) (h246 : e 2 + e 4 + e 6 ≤ 2)
    (h345 : e 3 + e 4 + e 5 ≤ 2) (h1236 : e 1 + e 2 + e 3 + e 6 ≤ 3)
    (h1245 : e 1 + e 2 + e 4 + e 5 ≤ 3) :
    e 1 + e 2 + e 3 + e 4 + e 5 + e 6 ≤ 4 := by
  omega

/-- The three bands win at both cutoffs, with prefix 61n/140 - 1 above. -/
theorem final_eleven_compare {n : ℕ} (h420 : 420 ∣ n) (h11 : ¬ 11 ∣ n) :
    finalRampCount 11 4 (61 * n / 140) n + 3 < 3 * n / 28 + 3 ∧
      finalRampCount 11 5 (79 * n / 140) n + 3 <
        n / 2 - (61 * n / 140 - 1) + 3 * n / 28 + 2 := by
  obtain ⟨hl, hu⟩ := final_eleven_floors h420 h11
  omega

/-- At 37/84 the interval wins below and the three bands win above. -/
theorem final_thirteen_compare {n : ℕ} (h4620 : 4620 ∣ n) (h13 : ¬ 13 ∣ n) :
    finalRampCount 13 5 (37 * n / 84) n + 4 <
      37 * n / 84 - n / 3 + 1 + triangularInverse (n - 2 * (37 * n / 84)) ∧
      finalRampCount 13 6 (47 * n / 84) n + 4 < n / 6 + 3 := by
  obtain ⟨hl, hu⟩ := final_thirteen_floors h4620 h13
  have hL : 0 < triangularInverse (n - 2 * (37 * n / 84)) := by
    have h := (triangularInverse_spec (n - 2 * (37 * n / 84))).2
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at h
    omega
  omega

end Erdos361.Reciprocal
