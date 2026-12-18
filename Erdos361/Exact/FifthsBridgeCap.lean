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

public import Erdos361.Exact.FifthsBridgeReceiver
import Erdos361.Exact.FifthsBridgeHalf

/-! # The half-period bound for pairs with an earlier tail -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row23

private theorem fifths_bridge_step {lo hi : ℝ} (h : lo ≤ hi) (c t : ℝ) :
    classRankStep 420 201 399 8 lo c t ≤ classRankStep 420 201 399 8 hi c t := by
  classical
  unfold classRankStep
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact h.trans (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem hx)

set_option maxHeartbeats 900000 in
theorem fifths_bridge_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s u v : ℝ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168)
    (heq : P s = (5 * s - 1) / 11) (hex : FifthsBridgeExclusions U S s)
    (ha₀ : 17 / 2000 < a) (ha₁ : a ≤ 3 / 70) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (htail : u + v - 3 * a / 2 ≤ 16 / 35) :
    windowMass P a u + windowMass P a v ≤ a / 2 := by
  have ha : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha
  have hEven := h420.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  have hH : 16 / 35 + 3 * a / 2 ≤ (1 + a) / 2 := by linarith
  have hHC : (16 : ℝ) / 35 ≤ 23 / 50 := by norm_num
  have hsorted (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v)
      (htail : u + v - 3 * a / 2 ≤ 16 / 35) : windowMass P a u + windowMass P a v ≤ a / 2 := by
    have htot : u + v ≤ 16 / 35 + 3 * a / 2 := by linarith
    apply truncatedPairCap_of_saturatedWindowCeilings hP hEven hy hH
      (show 0 < P s by linarith) _ hu huv htot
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
    · exact (fifths_bridge_nine hP h420 hs₀ hs₁ heq hy hX hZ (by linarith only [hx, ha, ha₁, hbud])
        hb hb₀ hA hAB hcard hmiss (hsat.mono fun _ hn => hn.2) hbud (by norm_num) htails).elim
    · exact (fifths_bridge_receiver hP hs₀ hs₁ heq hex ha₀.le ha₁ hprime
        hb₀ hA hAB hmiss hcard hsat htail').elim
    · by_cases h199 : e ≤ 199
      · obtain ⟨Q, arity, hq, hrep, hpair, hceil⟩ :=
          pairCapBoundedRamp he₁₇ h199 ho hdiv hs₀ hs₁
        have hepos : (0 : ℝ) < e := Nat.cast_pos.mpr he
        have hle : P s ≤ (5 * s - 1) / 11 - (a - 17 / 2000) / e := by
          apply profile_le_of_halfSupport_boundedRankCaps hP (by linarith) (by linarith)
            le_rfl (by linarith) (by linarith) (by linarith) hb h420 (A + B) hT₀ hcard htails
            arity hq hrep hpair
          intro ν hν
          unfold boundedRankReceiverEnvelope
          rw [div_le_iff₀ hepos, sub_mul, div_mul_cancel₀ _ hepos.ne']
          have hsum : (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q),
              (s - max a ((1 - 23 / 50) / (arity j : ℝ)))) ≤
              ∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q),
                (s - max (17 / 2000) ((1 - 23 / 50) / (arity j : ℝ))) :=
            Finset.sum_le_sum fun _ _ => sub_le_sub_left (max_le_max ha₀.le le_rfl) _
          have h := hceil ν hν
          unfold boundedRankReceiverEnvelope at h
          rw [div_le_iff₀ hepos, max_eq_right (by norm_num : (17 : ℝ) / 2000 ≤ (1 - 23 / 50) / 2)] at h
          rw [max_eq_right (by linarith : a ≤ (1 - 23 / 50) / 2)]
          linarith only [h, hsum]
        linarith only [hle, heq, div_pos (sub_pos.mpr ha₀) hepos]
      · have he201 : 201 ≤ e := by obtain ⟨k, hk⟩ := ho; omega
        have hle : P s ≤ (5 * s - 1) / 11 - (a - 17 / 2000) / 201 := by
          apply profile_le_of_halfSupport_largeRankCap_of_dvd (D := 420) (E₀ := 201) (M := 399)
            (K := 8) hP (by linarith) (by linarith) le_rfl (by linarith)
            (by linarith) (by norm_num) (by linarith) (by decide) he201 (by decide)
            ho hb h420 (by decide) (A + B) hT₀ hcard htails
          intro z hz
          rw [show (1 - 23 / 50 : ℝ) = 27 / 50 by norm_num,
            show ((27 / 50 : ℝ) / 2) = 27 / 100 by norm_num]
          have hi (x : ℝ) : IntervalIntegrable
              (fun t => s - classRankStep 420 201 399 8 x (27 / 50) t) volume 0 z :=
            intervalIntegrable_const.sub
              (classRankStep_monotone 420 201 399 8 x (27 / 50)).intervalIntegrable
          have hmono := intervalIntegral.integral_mono_on hz.1 (hi a) (hi (17 / 2000))
            (fun t _ => sub_le_sub_left (fifths_bridge_step ha₀.le (27 / 50) t) s)
          linarith only [rampEnvelope_le hs₀ hs₁ hz, hmono]
        linarith
  rcases le_total u v with h | h
  · exact hsorted u v hu h htail
  · rw [add_comm (windowMass P a u)]
    exact hsorted v u hv h (by linarith only [htail])

end Erdos361.Reciprocal
