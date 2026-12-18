module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
public import Erdos361.UpperBound.Rows.T7.DenseWord
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.Rows.Row6.Mid
import Erdos361.UpperBound.Rows.Row6.O2SoftFloor
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The saturation split on the left O2 band

A saturated consecutive triple gives a slope bound up to its purity height.
The already shortened W26 cutoff requires positive mass below that height
or shortly above it. Comparing the two bounds removes the upper part of
the saturated band, with a further improvement for Lev parameter five.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The left unsaturated case has parameter four, with the eighth block above the target. -/
structure O2LeftUnsaturated (D : O2Donor U S P a) : Prop where
  parameter : D.k = 4
  triple : P (37 / 84) - P (37 / 84 - 3 * a) ≤ a
  floor : 3 / 28 - a < P (37 / 84 - 3 * a)
  eight_above : 1 ≤ D.toPrefixDonor.left 8

/-- The left saturated case supplies the slope and soft bounds used by the interval duals. -/
structure O2LeftSaturated (D : O2Donor U S P a) : Prop where
  slope : T7.SlopeUpTo P (1 / 8) (5 * a - 9 / 28)
  soft : P (37 / 84) ≤ P (37 / 84 - 3 * a) + a + ((D.b - a) - (4 * a - 9 / 28)) / 8
  scale : a < 59 / 624
  scale_five : D.k = 5 → a < 77 / 816
  density : 15 / 32 - 7 * a / 2 < 6 * P (37 / 84 - 3 * a) + (D.b - a)
  eight_above_four : D.k = 4 → 1 ≤ D.toPrefixDonor.left 8

/-- A step-one block of parameter four cannot straddle the target at order eight. -/
private theorem left_eight_of_right (hP : StandingProfile U S P a) (D : O2Donor U S P a)
    (hd : D.d = 1) (hk : D.k = 4) (hR : 1 < 8 * a + 20 * P (37 / 84 - 3 * a)) :
    1 ≤ D.toPrefixDonor.left 8 := by
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 4 := hk
  have hno := D.toPrefixDonor.no_straddle_of_dvd hP (h := 8) (by rw [hk'])
    (by rw [hd']; norm_num) (Filter.Eventually.of_forall fun n => by rw [hd']; exact one_dvd n)
  have hr : 1 < D.toPrefixDonor.right 8 := by
    norm_num [A10.PrefixDonor.right, hd', hk']
    exact hR
  exact le_of_not_gt fun h => hno ⟨h, hr⟩

/-- A saturated triple bounds the slope through the purity height estimated with index eight. -/
private theorem o2_left_slope_of_excess (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    {δ : ℝ} (hδ : 0 < δ) (hmass : P (37 / 84) - P (37 / 84 - 3 * a) = a + δ) :
    T7.SlopeUpTo P (1 / 8) (5 * a - 9 / 28 + 8 * δ) := by
  let t : Fin 3 → ℝ := ![(37 / 84 : ℝ), 37 / 84 - a, 37 / 84 - 2 * a]
  have ht₀ : t 0 = 37 / 84 := rfl
  have ht₁ : t 1 = 37 / 84 - a := rfl
  have ht₂ : t 2 = 37 / 84 - 2 * a := rfl
  have hsum : ∑ i, t i = (3 * (37 / 84) - 3 * a : ℝ) := by
    rw [Fin.sum_univ_three, ht₀, ht₁, ht₂]
    ring
  have hwin : (∑ i, windowMass P a (t i)) = a + δ := by
    rw [Fin.sum_univ_three, ht₀, ht₁, ht₂]
    simp only [windowMass,
      show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring,
      show (37 / 84 : ℝ) - 2 * a - a = 37 / 84 - 3 * a by ring]
    linarith only [hmass]
  have ha : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha
  obtain ⟨T, -, hlim, hbud, hnest, -⟩ := inwardTrim (U : Filter ℕ) S P _ a (fun n => n) 1 3
    t hP.toIsProfile hx (tendsto_natCast_div_self hP.le_atTop) (by linarith)
    (fun i => by fin_cases i <;> simp [t] <;> linarith)
    (by rw [hsum]; linarith)
  obtain ⟨e, -, -, θ, he₀, hemax, hθ, -, ⟨-, he₈⟩, -, -, -, hpure⟩ :=
    saturatedTriple U S P a _ a δ t T hP hclass hx hlim hbud
      (fun i j hij => Eventually.of_forall (hnest i j hij)) hwin hδ
  have he₈' : (8 : ℝ) ≤ e := by exact_mod_cast he₈
  have hδe : (8 : ℝ) * δ ≤ (e : ℝ) * δ := mul_le_mul_of_nonneg_right he₈' hδ.le
  have hh : (5 * a - 9 / 28 + 8 * δ : ℝ) ≤ 1 := by
    have hcap := (le_div_iff₀ hδ).mp hemax
    linarith only [hcap, hδe, ha₂]
  refine (T7.slopeUpTo_or_denseBelow hP.toIsProfile (by norm_num) _).resolve_right ?_
  rintro ⟨u, v, hu, huv, hv, hdense⟩
  let B : ℝ := 5 * a - 9 / 28 + 8 * δ
  have hlabel : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, u * n < z → (z : ℝ) ≤ v * n →
      (z : ZMod e) = 0 := by
    filter_upwards [hpure, hθ.eventually (gt_mem_nhds (show 0 < B - v by exact sub_pos.mpr hv)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hp hθn hn
    intro z hz _ hzv
    by_contra hnz
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hnz' : z ≤ n := by
      exact_mod_cast (hzv.trans (mul_le_of_le_one_left hn'.le (hv.le.trans hh)))
    have hphysical := hp z hz hnz' hnz
    rw [hsum] at hphysical
    rw [div_lt_iff₀ hn'] at hθn
    have hmul := mul_le_mul_of_nonneg_right hδe hn'.le
    dsimp [B] at hθn
    nlinarith only [hzv, hphysical, hθn, hmul]
  have hcount := mul_sub_le_of_class hP he₀ hu huv hlabel
  have hcount₈ := mul_le_mul_of_nonneg_left he₈'
    (sub_nonneg.mpr (profile_monotone hP.toIsProfile huv))
  linarith only [hcount₈, hcount, hdense]

/-- The shortened profile bound controls which left saturation scales can survive. -/
theorem o2_left_cases_of_excess (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    (D : O2Donor U S P a) (hd : D.d = 1) (hw : 1 + 4 * a - 3 * (37 / 84) < D.b - a)
    (hk : D.k = 4 ∨ D.k = 5) (hexcess : 3 / 28 < P (37 / 84)) :
    O2LeftUnsaturated D ∨ O2LeftSaturated D := by
  let p := P (37 / 84 - 3 * a)
  let δ := P (37 / 84) - p - a
  have ha : 0 < a := by linarith
  have hspan := D.span
  by_cases hδ : 0 < δ
  swap
  · have hp : 3 / 28 - a < p := by dsimp [δ] at hδ; linarith
    have hk₄ : D.k = 4 := by
      rcases hk with h | h
      · exact h
      rw [hd, h] at hspan
      norm_num at hspan
      change 5 * p ≤ D.b - a at hspan
      linarith [D.b_le]
    have hR : 1 < 8 * a + 20 * p := by
      linarith
    exact Or.inl ⟨hk₄, by dsimp [δ, p] at hδ; linarith, hp,
      left_eight_of_right hP D hd hk₄ hR⟩
  have h420 : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  let H : ℝ := 5 * a - 9 / 28 + 8 * δ
  let L : ℝ := 1 / 4 - a
  have hSlope : T7.SlopeUpTo P (1 / 8) H :=
    o2_left_slope_of_excess hP h420 ha₁ ha₂ hδ (by dsimp [δ, p]; ring)
  have hfloor : a - 1 / 12 < P L := by
    have h := o2_left_trimmed_donor_bound hP hclass ha₁ ha₂ hexcess
    change P (37 / 84) ≤ P L - a + 4 / 21 at h
    linarith
  have haH : a ≤ H := by dsimp [H]; linarith
  have haL : a ≤ L := by dsimp [L]; linarith
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have hHL : H < L := by
    by_contra! h
    have hL := hSlope a L ha.le haL h
    rw [hzero, sub_zero] at hL
    dsimp [L] at hL
    linarith
  have hpH := hSlope a H ha.le haH le_rfl
  rw [hzero, sub_zero] at hpH
  have hwpos : 0 < D.b - a := by linarith only [hw, ha₁]
  have hspanHi₄ (h₄ : D.k = 4) : D.b - a ≤ 5 * p := by
    have h := D.span_hi
    norm_num [hd, h₄] at h
    exact sub_le_iff_le_add.mpr h
  have hspanHi : D.b - a ≤ 6 * p := by
    rcases hk with h₄ | h₅
    · linarith only [hspanHi₄ h₄, hwpos]
    · have h := D.span_hi
      norm_num [hd, h₅] at h
      exact sub_le_iff_le_add.mpr h
  have hHb : H < D.b := by
    by_contra! h
    have hb := hSlope a D.b ha.le D.b_ge h
    rw [hzero, sub_zero, ← D.mass_eq] at hb
    change p ≤ (1 / 8) * (D.b - a) at hb
    linarith only [hb, hspanHi, hwpos]
  have hdensity : 15 / 32 - 7 * a / 2 < 6 * p + (D.b - a) := by
    have hb := profile_sub_le hP.toIsProfile hHb.le
    rw [← D.mass_eq] at hb
    change p - P H ≤ D.b - H at hb
    dsimp [H, δ] at hb
    have hPcap := hpH
    dsimp [H, δ] at hPcap
    linarith only [hb, hPcap, hexcess]
  have hsite := profile_sub_le hP.toIsProfile hHL.le
  have hup : P L ≤ 17 / 32 - 11 * a / 2 - 7 * δ := by
    dsimp [H, L] at hpH hsite
    linarith only [hpH, hsite]
  refine Or.inr ⟨hSlope.anti (by dsimp [H]; linarith), ?_, by linarith, ?_, hdensity, ?_⟩
  · have h := o2_profile_le_soft_donor hP hclass ha₁ ha₂ D.b_ge D.b_le
      (D.smallStep hP (by rw [hd]; norm_num))
    rw [max_eq_right (by linarith only [hw])] at h
    linarith only [h]
  · intro h₅
    rw [hd, h₅] at hspan
    norm_num at hspan
    change 5 * p ≤ D.b - a at hspan
    have hδ₅ : (2 / 21 - a) / 5 < δ := by
      dsimp [δ]
      linarith [D.b_le]
    linarith only [hfloor, hup, hδ₅]
  · intro h₄
    apply left_eight_of_right hP D hd h₄
    change 1 < 8 * a + 20 * p
    linarith only [hdensity, hspanHi₄ h₄, ha₁]

end Erdos361.Row6
