module

public import Erdos361.Exact.FinalRampRankCount
import Mathlib.Tactic.NormNum

/-! # Local upper bounds for the last two prime ramps -/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem final_eleven_gain {l : ℕ} (hl : l = 4 ∨ l = 5) (e : ℕ → ℤ)
    (hf : FinalRampFeasible 10 l e) : (∑ i ∈ Finset.range l, e (i + 1)) ≤ 3 := by
  rcases hl with rfl | rfl
  · have h1234 := hf 1 2 [3, 4] (by decide)
    simp +decide [elevenCost] at h1234
    norm_num [Finset.sum_range_succ]
    omega
  · have h1234 := hf 1 2 [3, 4] (by decide)
    have h55 := hf 5 5 [] (by decide)
    have h145 := hf 1 4 [5] (by decide)
    have h235 := hf 2 3 [5] (by decide)
    simp +decide [elevenCost] at h1234 h55 h145 h235
    norm_num [Finset.sum_range_succ]
    omega

private theorem final_thirteen_partition_gain {l : ℕ} (hl : l = 5 ∨ l = 6) (e : ℕ → ℤ)
    (hf : FinalRampFeasible 12 l e) : (∑ i ∈ Finset.range l, e (i + 1)) ≤ 4 := by
  rcases hl with rfl | rfl
  · have h4422 := hf 4 2 [4, 2] (by decide)
    have h5331 := hf 5 3 [3, 1] (by decide)
    have h5421 := hf 5 4 [2, 1] (by decide)
    simp +decide [elevenCost] at h4422 h5331 h5421
    norm_num [Finset.sum_range_succ]
    exact final_thirteen_gain (by omega) (by omega) (by omega)
  · have h156 := hf 1 5 [6] (by decide)
    have h246 := hf 2 4 [6] (by decide)
    have h345 := hf 3 4 [5] (by decide)
    have h1236 := hf 1 2 [3, 6] (by decide)
    have h1245 := hf 1 2 [4, 5] (by decide)
    simp +decide [elevenCost] at h156 h246 h345 h1236 h1245
    norm_num [Finset.sum_range_succ]
    exact final_thirteen_gain_high (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Four or five active classes give a gain of at most three. -/
theorem final_eleven_upper {n M l : ℕ} {A : Finset ℕ}
    (hd : 10 ∣ n) (h11 : ¬ 11 ∣ n) (hv : 100000 ≤ n / 10) (hl : l = 4 ∨ l = 5)
    (hlo : l * (n / 10) + (n / 10) / 100 ≤ M)
    (hhi : M + (n / 10) / 1000 < (l + 1) * (n / 10))
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A n)
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * (n / 10) [MOD 11] →
      j * (n / 10) ≤ y + (n / 10) / 1000) :
    A.card ≤ finalRampCount 11 l M n + 3 := by
  have he : (11 - 1) * (n / 10) = n := Nat.mul_div_cancel' hd
  have h := final_ramp_count (p := 11) (Or.inl rfl) (by rw [he]; exact h11) hv
    (by omega) hlo hhi hA (by rw [he]; exact ha)
    (fun y hy j hj => hedge y hy j (by omega)) (final_eleven_gain hl)
  rwa [he] at h

/-- Five or six active classes give a gain of at most four. -/
theorem final_thirteen_upper {n M l : ℕ} {A : Finset ℕ}
    (hd : 12 ∣ n) (h13 : ¬ 13 ∣ n) (hv : 100000 ≤ n / 12) (hl : l = 5 ∨ l = 6)
    (hlo : l * (n / 12) + (n / 12) / 100 ≤ M)
    (hhi : M + (n / 12) / 1000 < (l + 1) * (n / 12))
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A n)
    (hedge : ∀ y ∈ A, ∀ j : ℕ, j ≤ 12 → y ≡ j * (n / 12) [MOD 13] →
      j * (n / 12) ≤ y + (n / 12) / 1000) :
    A.card ≤ finalRampCount 13 l M n + 4 := by
  have he : (13 - 1) * (n / 12) = n := Nat.mul_div_cancel' hd
  have h := final_ramp_count (p := 13) (Or.inr rfl) (by rw [he]; exact h13) hv
    (by omega) hlo hhi hA (by rw [he]; exact ha)
    (fun y hy j hj => hedge y hy j (by omega)) (final_thirteen_partition_gain hl)
  rwa [he] at h

end Erdos361.Reciprocal
