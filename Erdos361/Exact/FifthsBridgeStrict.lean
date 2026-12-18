module

public import Erdos361.UpperBound.Rows.Row23.WindowRows
import Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.General.TruncatedPairs
import Erdos361.UpperBound.Rows.Row5.PairCapBounded
import Erdos361.UpperBound.Rows.Row5.PairCapLarge
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


/-! # Strict rank bounds at the switch -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row5

private theorem fifths_bridge_step_mono {d k : ℕ} {lo hi : ℝ} (h : lo ≤ hi) (c t : ℝ) :
    classRankStep d 201 399 k lo c t ≤ classRankStep d 201 399 k hi c t := by
  classical
  unfold classRankStep
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact h.trans (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem hx)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
  {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)}

private theorem fifths_bridge_large {d k : ℕ} {lo C : ℝ}
    (hP : StandingProfile U S P a) (heq : P (59 / 140) = 1 / 10)
    (ha : lo < a) (hl : lo < 1 / 4) (hc : 2 / 5 ≤ C) (hc' : C ≤ 1 / 2)
    (he : 201 ≤ e) (ho : Odd e) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hd : ∀ᶠ n in U, d ∣ n) (hd' : 105 ∣ d) (hT : 0 ∈ T) (hcard : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C)
    (hint : ∀ z ∈ Icc (0 : ℝ) (5 / 18), (59 / 140 - lo) / 201 +
      (∫ t in 0..z, (59 / 140 - classRankStep d 201 399 k lo (1 - C) t)) +
      (5 / 9 - 2 * z) * (59 / 140 - (1 - C) / 2) ≤ 1 / 10) : False := by
  let l := min a (1 / 4)
  have hll : lo < l := lt_min ha hl
  have hle : l ≤ 1 / 4 := min_le_right _ _
  have h : P (59 / 140) ≤ 1 / 10 - (l - lo) / 201 := by
    apply profile_le_of_halfSupport_largeRankCap_of_dvd (D := d) (E₀ := 201) (M := 399) (K := k)
      hP (by norm_num) (by norm_num) (show l ≤ a from min_le_left _ _) (by linarith)
      (by linarith) (by linarith) (by linarith) (by decide) he (by decide)
      ho hb hd hd' T hT hcard htail
    intro z hz
    have hi (x : ℝ) : IntervalIntegrable
        (fun t => 59 / 140 - classRankStep d 201 399 k x (1 - C) t) volume 0 z :=
      intervalIntegrable_const.sub
        (classRankStep_monotone d 201 399 k x (1 - C)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hz.1 (hi l) (hi lo)
      (fun t _ => sub_le_sub_left (fifths_bridge_step_mono hll.le (1 - C) t) (59 / 140))
    norm_num only [Nat.cast_ofNat]
    linarith only [hint z hz, hmono]
  linarith

theorem fifths_bridge_strict {d : ℕ} {lo C : ℝ}
    (hP : StandingProfile U S P a) (heq : P (59 / 140) = 1 / 10)
    (hcase : (d = 420 ∧ lo = 3 / 70 ∧ C = 1 / 2 - 3 / 70) ∨
      (d = 4620 ∧ lo = 1 / 24 ∧ C = 1 / 2 - 1 / 24) ∨
      (d = 4620 ∧ lo = 1 / 100 ∧ C = 23 / 50))
    (ha : lo < a) (he : 17 ≤ e) (ho : Odd e) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hd : ∀ᶠ n in U, d ∣ n) (hdiv : ¬ e ∣ d) (hT : 0 ∈ T) (hcard : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C) : False := by
  have hdata : lo < 1 / 4 ∧ 2 / 5 ≤ C ∧ C ≤ 1 / 2 ∧ 105 ∣ d := by
    rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num
  obtain ⟨hl, hc, hc', hd'⟩ := hdata
  by_cases h199 : e ≤ 199
  · obtain ⟨r, hr, Q, arity, hq, hrep, hpair, hceil⟩ :
        ∃ r : ℝ, r ≤ lo ∧ ∃ (Q : ℕ) (arity : ℕ → ℕ), (e - 1) / 2 + 1 ≤ Q ∧
          (∀ j ∈ Finset.Icc 1 ((e - 1) / 2), 0 < arity j → ClassRepeatRankOK d e j (arity j)) ∧
          ClassPairedRanksOK d e ((e - 1) / 2) Q ∧ ∀ ν ≤ (e - 1) / 2,
            boundedRankReceiverEnvelope (59 / 140) r C e ν Q arity ≤ 1 / 10 := by
      rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact ⟨_, le_rfl, pairCapBounded420 he h199 ho hdiv⟩
      · exact ⟨_, le_rfl, pairCapBounded4620 he h199 ho hdiv⟩
      · exact ⟨21 / 5000, by norm_num, pairCapBoundedSmall he h199 ho hdiv⟩
    let l := min a (1 / 4)
    have hll : r < l := hr.trans_lt (lt_min ha hl)
    have hle : l ≤ 1 / 4 := min_le_right _ _
    have hepos : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
    have h : P (59 / 140) ≤ 1 / 10 - (l - r) / e := by
      apply profile_le_of_halfSupport_boundedRankCaps hP (by norm_num) (by norm_num)
        (show l ≤ a from min_le_left _ _) (by linarith) (by linarith) (by linarith) hb hd T
        hT hcard htail arity hq hrep hpair
      intro ν hν
      unfold boundedRankReceiverEnvelope
      rw [div_le_iff₀ hepos, sub_mul, div_mul_cancel₀ _ hepos.ne']
      have hsum : (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q),
          (59 / 140 - max l ((1 - C) / (arity j : ℝ)))) ≤
          ∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q),
            (59 / 140 - max r ((1 - C) / (arity j : ℝ))) :=
        Finset.sum_le_sum fun _ _ => sub_le_sub_left (max_le_max hll.le le_rfl) _
      have h := hceil ν hν
      unfold boundedRankReceiverEnvelope at h
      rw [div_le_iff₀ hepos, max_eq_right (by linarith : r ≤ (1 - C) / 2)] at h
      rw [max_eq_right (by linarith : l ≤ (1 - C) / 2)]
      linarith only [h, hsum]
    linarith only [h, heq, div_pos (sub_pos.mpr hll) hepos]
  · have he201 : 201 ≤ e := by obtain ⟨k, hk⟩ := ho; omega
    rcases hcase with ⟨_, rfl, hc₀⟩ | ⟨_, rfl, hc₀⟩ | ⟨rfl,rfl,rfl⟩
    · subst C
      apply fifths_bridge_large (k := 40) hP heq ha hl hc hc' he201 ho hb
        (hd.mono fun _ hn => hd'.trans hn) dvd_rfl hT hcard htail
      exact fun _ hz => pairCapLargeEnvelope (by norm_num) hz
    · subst C
      apply fifths_bridge_large (k := 40) hP heq ha hl hc hc' he201 ho hb
        (hd.mono fun _ hn => hd'.trans hn) dvd_rfl hT hcard htail
      exact fun _ hz => pairCapLargeEnvelope (by norm_num) hz
    · exact fifths_bridge_large (k := 8) hP heq ha hl hc hc' he201 ho hb hd hd' hT hcard htail
        fun _ hz => pairCapLargeSmallEnvelope (Or.inr ⟨rfl,rfl⟩) hz

end Erdos361.Reciprocal
