module

public import Erdos361.UpperBound.Rows.Row16.G15RetainedConductor
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Conductor extraction in the late Row 16 retained prefix -/

@[expose] public section

open Filter

namespace Erdos361.Row16

/-- The largest compatible label-zero conductor for each late retained-prefix order. -/
noncomputable def floorRetainedHeight (d : ℕ) : ℝ :=
  if d = 7 then 4 / 35 else 3 / (5 * (d : ℝ))

private theorem zero_tail_height_mono {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {d : ℕ} {H H' : ℝ} (h : H ≤ H') (ht : LabelTail U S d 0 H) : LabelTail U S d 0 H' := by
  intro ε hε
  filter_upwards [ht ε hε] with n hn
  intro z hz hZ
  exact hn z hz ((mul_le_mul_of_nonneg_right (show H + ε ≤ H' + ε by linarith only [h])
    (Nat.cast_nonneg n)).trans hZ)

/-- A retained prefix exceeding both allowances yields one of the six conductor
orders. Its physical height is at most `4/35` at seven and `3/(5*d)` otherwise. -/
theorem floor_retained_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a p : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 5)
    (hex : max (g15PrefixCap p) (p / 16) < P p) :
    ∃ d, (d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 13 ∨ d = 14) ∧
      LabelTail U S d 0 (floorRetainedHeight d) := by
  let z := max (g15PrefixCap p) (p / 16)
  have hp₀ : 0 < p := by
    by_contra! h
    have hz := le_max_right (g15PrefixCap p) (p / 16)
    rw [Shared.profile_of_nonpos hP.toIsProfile h] at hex
    linarith only [hp, hex, hz]
  have hq : g15PrefixCap p ≤ z := le_max_left _ _
  have hz := (g15_prefixCap_pos hp₀ hp').trans_le hq
  have hz' : z ≤ p := hex.le.trans (Shared.profile_le_self hP.toIsProfile hp)
  have henv := g15_prefixCap_envelope hp₀ hp' hq hz'
  obtain ⟨d, k, hd, hk, hdno, hpack, htail⟩ := r40_densePrefix_tail hP h60 hp hz henv hex
  have hdk : d * k < 16 := by
    have hZp : p / 16 ≤ z := le_max_right _ _
    have hdkR : (0 : ℝ) ≤ (d : ℝ) * k := by positivity
    have hh := (mul_le_mul_of_nonneg_left hZp hdkR).trans_lt hpack
    have hR : (d : ℝ) * k < 16 := by
      by_contra! h
      have hP16 : 0 ≤ p / 16 := by positivity
      have hmul := mul_le_mul_of_nonneg_right h hP16
      linarith only [hmul, hh]
    exact_mod_cast hR
  have hdpos : 0 < d := by omega
  have hdhi : d < 16 := (Nat.le_mul_of_pos_right _ hk).trans_lt hdk
  have hdCases : d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 13 ∨ d = 14 := by
    interval_cases d <;> first | exact (hdno (by decide)).elim | norm_num
  have hkCases : k = 1 ∨ (k = 2 ∧ d = 7) := by
    by_cases h : 3 ≤ k
    · have hprod := Nat.mul_le_mul hd h
      omega
    · by_cases h' : 8 ≤ d
      · by_cases hk' : 2 ≤ k
        · have hprod := Nat.mul_le_mul h' hk'
          omega
        · omega
      · omega
  refine ⟨d, hdCases, zero_tail_height_mono ?_ htail⟩
  rcases hkCases with rfl | ⟨rfl, rfl⟩
  · have hlim := g15_upper_order_conductor_one hp₀ hp' hdpos hq
    have hR : (1 : ℝ) * (2 * p - ((1 : ℝ) + 1) * d * z) ≤ 3 / (5 * (d : ℝ)) := by
      linarith only [hlim]
    push_cast
    unfold floorRetainedHeight
    by_cases h : d = 7
    · subst d
      simp only [ite_true]
      norm_num at hR ⊢
      linarith only [hR]
    · simp only [ite_eq_right h]
      exact hR
  · norm_num [floorRetainedHeight] at hpack ⊢
    have hsmall := (g15_prefixCap_lower hp₀ hp').trans hq
    have hsq : 0 ≤ (p - 2 / 35) ^ 2 := sq_nonneg _
    nlinarith only [hsmall, hsq]

end Erdos361.Row16
