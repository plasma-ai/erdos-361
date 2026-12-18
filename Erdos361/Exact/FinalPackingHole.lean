module

public import Erdos361.UpperBound.General.ForbiddenScales
public import Erdos361.UpperBound.General.Windows
import Erdos361.Certificates.Row24UpperPacking.PeriodRanks
import Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.UpperBound.General.TruncatedPairs
import Erdos361.UpperBound.Rows.Row6.O1Gap
import Erdos361.UpperBound.Shared.Profile
import all Erdos361.Exact.FinalModElevenCap
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The open generator interval in the upper packing region

For a least scale above 2/21 the zero class saves strictly in both
rank estimates. The resulting period cap excludes the interior of the
generator interval even at equality. Its endpoints can therefore be
used interchangeably in the profile.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Pointwise

namespace Erdos361.Reciprocal

open Certificates.Row24UpperPacking

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A saturated pair with tails from 17/42 forces a strict loss in the zero class. -/
private theorem packing_rank_lt (hP : StandingProfile U S P a)
    (h105 : ∀ᶠ n in U, 105 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha : 2 / 21 < a)
    {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)} (he : 0 < e) (hOdd : Odd e) (hb₀ : b ≠ 0)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hrank : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c (17 / 42)) :
    P s < (5 * s - 1) / 11 := by
  let lo := min a ((1 - 17 / 42) / 2)
  have hlo : 2 / 21 < lo := lt_min ha (by norm_num)
  have hloa : lo ≤ a := min_le_left _ _
  have hloC : lo ≤ (1 - 17 / 42) / 2 := min_le_right _ _
  have hmiss : ¬ e ∣ 105 := by
    intro hd
    obtain ⟨n, hdn, hbn⟩ := (h105.and hb).exists
    exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hdn)))
  by_cases h199 : e ≤ 199
  · have he9 : 9 ≤ e := by
      by_contra! h
      interval_cases e <;> first | exact hmiss (by decide) | norm_num [Nat.odd_iff] at hOdd
    obtain ⟨i, rfl, hq, hrep, hpair, hceil⟩ :=
      periodBoundedRanks he9 h199 hOdd hmiss hs₀ hs₁
    have hepos : (0 : ℝ) < i.e := Nat.cast_pos.mpr he
    apply lt_of_le_of_lt _ (sub_lt_self _ (div_pos (sub_pos.mpr hlo) hepos))
    apply profile_le_of_halfSupport_boundedRankCaps hP (by linarith) (by linarith) hloa
      (by linarith) (by norm_num) (by linarith) hb h105 T hT₀ hrank htail i.arity hq hrep hpair
    intro ν hν
    unfold boundedRankReceiverEnvelope
    rw [div_le_iff₀ hepos, sub_mul, div_mul_cancel₀ _ hepos.ne']
    have hsum : (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
        (s - max lo ((1 - 17 / 42) / (i.arity j : ℝ)))) ≤
        ∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
          (s - max (2 / 21) ((1 - 17 / 42) / (i.arity j : ℝ))) :=
      Finset.sum_le_sum fun _ _ => sub_le_sub_left (max_le_max hlo.le le_rfl) _
    rw [max_eq_right hloC]
    have h := hceil ν hν
    rw [max_eq_right (hlo.le.trans hloC)] at h
    linarith only [h, hsum]
  · have he201 : 201 ≤ e := by
      obtain ⟨k, hk⟩ := hOdd
      omega
    apply lt_of_le_of_lt _ (sub_lt_self _ (div_pos (sub_pos.mpr hlo) (by norm_num : (0 : ℝ) < 201)))
    apply profile_le_of_halfSupport_largeRankCap (M := 399) (K := 40) hP
      (by linarith) (by linarith) hloa hloC (by linarith) (by norm_num)
      (by linarith) (by decide) he201 (by decide) hOdd hb h105 T hT₀ hrank htail
    intro z hz
    have hi (x : ℝ) : IntervalIntegrable
        (fun t => s - classRankStep 105 201 399 40 x (1 - 17 / 42) t) volume 0 z :=
      intervalIntegrable_const.sub
        (classRankStep_monotone 105 201 399 40 x (1 - 17 / 42)).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hz.1 (hi lo) (hi (2 / 21))
      (fun t _ => sub_le_sub_left (classRankStep_scale hlo.le (1 - 17 / 42) t) s)
    linarith only [periodLargeRanks hs₀ hs₁ z hz, hmono]

/-- Every actual period of scale at least 2/21 obeys the pair cap at equality. -/
theorem final_packing_period_cap (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (heq : P s = (5 * s - 1) / 11) (ha : 2 / 21 < a) {y : ℕ → ℕ} {Y : ℝ}
    (hy : IsActualPeriod U S y Y) (hY : 2 / 21 ≤ Y) : WindowPairCap P Y := by
  have hEven : ∀ᶠ n : ℕ in U, Even n := h420.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  have h105 : ∀ᶠ n : ℕ in U, 105 ∣ n := h420.mono fun _ => (by decide : 105 ∣ 420).trans
  have key {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    apply truncatedPairCap_of_saturatedWindowCeilings (C := 1 / 2 - Y) hP hEven hy
      (by linarith) (show 0 < P s by linarith) _ hu huv (by linarith)
    intro x z e b A B L R _ _ _ he hOdd hb₀ hA₀ hAB _ hrank _ _ hsaturated htail
    have hb := hsaturated.mono fun _ hn => hn.1
    have hT₀ : (0 : ZMod e) ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
    have htail' : ∀ c ∈ A + B, LabelTail U S e c (17 / 42) :=
      fun c hc => labelTail_raise (by linarith) (htail c hc)
    exact (heq.ge.not_gt (packing_rank_lt hP h105 hs₀ hs₁ ha he hOdd hb₀ hb hT₀ hrank htail')).elim
  intro u v hu hv hbud
  rcases le_total u v with huv | hvu
  · exact key hu huv hbud
  · rw [add_comm]
    exact key hv hvu (by linarith)

/-- Four reversed windows exclude every period strictly inside the generator interval. -/
theorem final_packing_forbidden (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (heq : P s = (5 * s - 1) / 11) (ha : 2 / 21 < a) :
    ForbiddenInterval U S ((24 * s - 7) / 33) ((5 * s - 1) / 11) := by
  apply forbiddenInterval_of_limits hP.le_atTop
  intro y Y hβ hB hy hlim
  have hY : 2 / 21 ≤ Y := by linarith
  have hper : IsActualPeriod U S y Y := ⟨hy, hlim, by linarith⟩
  have hcap := final_packing_period_cap hP h420 hs₀ hs₁ heq ha hper hY
  set τ := min s ((1 + 7 * Y) / 4) with hτ
  have hτs : τ ≤ s := min_le_left _ _
  have hτ₇ : τ ≤ (1 + 7 * Y) / 4 := min_le_right _ _
  have hsum := pairedPrefix hP hper.pos.le hcap (K := 4) (T := τ)
    (by linarith) (by norm_num; linarith) (by norm_num; linarith)
  have hsite := Shared.profile_sub_le hP.toIsProfile hτs
  norm_num at hsum
  rcases min_choice s ((1 + 7 * Y) / 4) with h | h <;> linarith [hτ.trans h]

/-- The profile is constant across the open generator interval, including its endpoints. -/
theorem final_packing_hole (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (heq : P s = (5 * s - 1) / 11) (ha : 2 / 21 < a) :
    P ((24 * s - 7) / 33) = P ((5 * s - 1) / 11) := by
  have hle : (24 * s - 7) / 33 ≤ (5 * s - 1) / 11 := by linarith
  exact le_antisymm (Shared.profile_monotone hP.toIsProfile hle)
    (Row6.profile_le_of_forbidden hP.toIsProfile hle
      (final_packing_forbidden hP h420 hs₀ hs₁ heq ha))

end Erdos361.Reciprocal
