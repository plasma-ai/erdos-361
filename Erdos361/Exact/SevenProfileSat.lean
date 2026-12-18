module

public import Erdos361.Exact.SevenProfileSatFinite
public import Erdos361.Exact.SevenProfileSatSmall
import Erdos361.UpperBound.Rows.Row16.FloorSaturatedLarge
import Mathlib.Tactic.NormNum

/-! # Strict inequality for every saturated quotient at three tenths -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- A saturated pair cannot reach the order-seven ramp if the prefix
misses a positive proportion of the multiples of seven. -/
theorem seven_saturated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 60 ∣ n)
    (_ha : 0 ≤ a) (ha' : a ≤ 17 / 200) (he : 7 ≤ e) (ho : Odd e) (hen : ¬ e ∣ 60)
    (hb : b ≠ 0) (hc : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htgt : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * (3/10) + Row16.floorTrimLoss (3/10) a))
    (h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S (3/10) 7 μ lam → μ 0 < 3/10) :
    P (3/10) < 13 / 210 := by
  have hs₀ : (8 / 27 : ℝ) ≤ 3 / 10 := by norm_num
  have hs₁ : (3 / 10 : ℝ) ≤ 256 / 825 := by norm_num
  rw [show (13 / 210 : ℝ) = (2 * (3 / 10) - 1 / 6) / 7 by norm_num]
  by_cases hlarge : 43 ≤ e
  · exact Row16.floor_saturated_large_profile hP hd hlarge hs₀ hs₁ ha' htgt hc hcard hmiss htail
  by_cases hfinite : 11 ≤ e
  · exact seven_saturated_finite hP hd hfinite (lt_of_not_ge hlarge) ho hen hs₀ hs₁ ha'
      htgt hc hcard hmiss htail
  have hsmall : e = 7 ∨ e = 9 := by obtain ⟨k, hk⟩ := ho; omega
  exact seven_saturated_small hP hd hsmall hs₀ hs₁ ha' htgt hb hc hcard hmiss htail h7

end Erdos361.Reciprocal
