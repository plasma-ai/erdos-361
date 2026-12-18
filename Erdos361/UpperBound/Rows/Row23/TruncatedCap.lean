module

public import Erdos361.UpperBound.Rows.Row23.WindowRows
import Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.General.TruncatedPairs
import Erdos361.UpperBound.Rows.Row5.PairCapBounded
import Erdos361.UpperBound.Rows.Row23.PrimeReceiver
import Erdos361.UpperBound.Rows.Row23.RankEnvelope
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The truncated half-period bound on the Row 23 ramp -/

@[expose] public section

open Filter Set
open scoped Pointwise

namespace Erdos361.Row23

open Shared

/-- **Half-period cap.** The half-period cap holds at the least period throughout the moving
ramp. -/
theorem truncatedRampCap : TruncatedRampCap := by
  intro U S P a s u v hP hclass hs₀ hs₁ hex ha₀ ha₁ hu hv _ _ hbudget htail
  have ha : 0 < a := by linarith only [ha₀]
  have hy := leastPositive_actualPeriod hP ha
  have h420 := hclass.mono fun _ hn => hn.1
  have hEven := h420.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  let H := min (23 / 50) (1 / 2 - a)
  have hHC : H ≤ 23 / 50 := min_le_left _ _
  have hH : H + 3 * a / 2 ≤ (1 + a) / 2 := by
    have h : H ≤ 1 / 2 - a := min_le_right _ _
    linarith only [h]
  have hsorted (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + a)
      (htail : u + v - 3 * a / 2 ≤ 23 / 50) : windowMass P a u + windowMass P a v ≤ a / 2 := by
    have htot : u + v ≤ H + 3 * a / 2 := by
      have h : u + v - 3 * a / 2 ≤ H := le_min htail (by linarith only [hbudget])
      linarith only [h]
    apply truncatedPairCap_of_saturatedWindowCeilings hP hEven hy hH hex _ hu huv htot
    intro x z e b A B X Z hx _ hxz he ho hb₀ hA hAB hmiss hcard hX hZ hsat htail'
    have hb := hsat.mono fun _ hn => hn.1
    have hbud : 2 * (x + z) ≤ 1 + a := by linarith only [hxz, hH]
    have hdiv := not_dvd_of_label hb₀ hb h420
    have hT₀ : (0 : ZMod e) ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hA (hAB hA)
    have htails (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c (23 / 50) := by
      intro ε hε
      filter_upwards [htail' c hc ε hε] with n hn w hw hcut
      exact hn w hw ((mul_le_mul_of_nonneg_right (add_le_add hHC (le_refl ε)) (Nat.cast_nonneg n)).trans hcut)
    have hcases : e = 9 ∨ (e = 11 ∨ e = 13) ∨ 17 ≤ e := by
      by_cases h : 17 ≤ e
      · exact Or.inr (Or.inr h)
      · have hlt := Nat.lt_of_not_ge h
        interval_cases e <;> first | exact Or.inl rfl | exact Or.inr (Or.inl (Or.inl rfl)) |
          exact Or.inr (Or.inl (Or.inr rfl)) | exact (hdiv (by decide)).elim | norm_num [Nat.odd_iff] at ho
    rcases hcases with rfl | hprime | he₁₇
    · exact (orderNine_false hP h420 hs₀ hs₁ hex hy hX hZ (by linarith only [hx, ha, ha₁, hbud])
        hb hb₀ hA hAB hcard hmiss (hsat.mono fun _ hn => hn.2) hbud (by norm_num) htails).elim
    · exact (primeCeiling hP h420 hs₀ hs₁ hex ha₀ ha₁ hprime hb₀ hA hAB hmiss hcard hsat htails).trans
        (by linarith only [hs₀])
    · by_cases he₁₉₉ : e ≤ 199
      · obtain ⟨Q, arity, hQ, hre, hpair, hnum⟩ := pairCapBoundedRamp he₁₇ he₁₉₉ ho hdiv hs₀ hs₁
        exact profile_le_of_halfSupport_boundedRankCaps hP (by linarith only [hs₀]) (by linarith only [hs₁])
          ha₀ (by linarith only [hs₀]) (by norm_num) (by linarith only [hs₁])
          hb h420 (A + B) hT₀ hcard htails arity hQ hre hpair hnum
      · have he₂₀₁ : 201 ≤ e := by obtain ⟨k, hk⟩ := ho; omega
        exact profile_le_of_halfSupport_largeRankCap_of_dvd (D := 420) (E₀ := 201) (M := 399) (K := 8)
          hP (by linarith only [hs₀]) (by linarith only [hs₁]) ha₀ (by norm_num)
          (by linarith only [hs₀]) (by norm_num) (by linarith only [hs₁]) (by decide) he₂₀₁
          (by decide) ho hb h420 (by decide) (A + B) hT₀ hcard htails (by
            intro z hz
            rw [show (1 - 23 / 50 : ℝ) = 27 / 50 by norm_num,
              show ((27 / 50 : ℝ) / 2) = 27 / 100 by norm_num]
            exact rampEnvelope_le hs₀ hs₁ hz)
  rcases le_total u v with h | h
  · exact hsorted u v hu h hbudget htail
  · rw [add_comm (windowMass P a u)]
    exact hsorted v u hv h (by linarith only [hbudget]) (by linarith only [htail])

end Erdos361.Row23
