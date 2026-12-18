module

public import Erdos361.UpperBound.Rows.Row24.UpperPacking
public import Erdos361.UpperBound.Rows.Row24.Triple
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Rows.Row24.Receiver
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Upper packing donor branches with compatible fifth and ninth powers -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The lower and upper limiting endpoints of the translated donor block. -/
def UpperPackingDonor.left (D : UpperPackingDonor U S P a s) (h : ℕ) : ℝ :=
  h * a + 2 * D.parameter * (D.top - a) -
    D.parameter * (D.parameter + 1) * D.step * P (s - 3 * a)

def UpperPackingDonor.right (D : UpperPackingDonor U S P a s) (h : ℕ) : ℝ :=
  h * a + (h - 2 * (D.parameter : ℝ)) * (D.top - a) +
    D.parameter * (D.parameter + 1) * D.step * P (s - 3 * a)

/-- A compatible translated donor block cannot straddle the target. -/
theorem UpperPackingDonor.no_straddle_compatible (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) {h : ℕ}
    (hclass : ∀ᶠ n : ℕ in U, (n : ZMod D.step) = h * D.label) (hh : 2 * D.parameter ≤ h)
    (hl : D.left h < 1) : D.right h ≤ 1 := by
  by_contra! hr
  obtain ⟨A, Z, hA, hZ, hfill⟩ := D.blocks h hh
  have hA' := hA.eventually (gt_mem_nhds hl)
  have hZ' := hZ.eventually (lt_mem_nhds hr)
  have hbad : ∀ᶠ n : ℕ in U, False := by
    filter_upwards [hP.omits, hclass, hA', hZ', hfill, hP.le_atTop (eventually_gt_atTop 0)] with
      n hom hc hAn hZn hfilln hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hleft := (div_lt_one hn').mp hAn
    have hright := (lt_div_iff₀ hn').mp hZn
    apply hom
    apply hfilln
    · exact hc
    · exact hleft.le
    · simpa only [one_mul] using hright.le
  exact hbad.exists.choose_spec

/-- If the step divides both the target class and the block arity, their lattices agree. -/
theorem UpperPackingDonor.no_straddle (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {h : ℕ} (hD : D.step ∣ 420) (hd : D.step ∣ h) (hh : 2 * D.parameter ≤ h)
    (hl : D.left h < 1) : D.right h ≤ 1 :=
  D.no_straddle_compatible hP (h420.mono fun n hc => by
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hD.trans hc), (ZMod.natCast_eq_zero_iff _ _).mpr hd,
      zero_mul]) hh hl

private theorem UpperPackingDonor.layer (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) {l m : ℝ} (hl : 0 ≤ l) (hlm : l ≤ m) (hm : m ≤ s - 3 * a) :
    (P m - P l) * D.step ≤ m - l := by
  classical
  have : NeZero D.step := ⟨by have := D.step_pos; omega⟩
  have hcut (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun n : ℕ => (⌊x * (n : ℝ)⌋₊ : ℝ) / n) U (𝓝 x) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hx))
  have h := Row3.layer_le_of_labels hP (hcut l hl) (hcut m (hl.trans hlm)) {D.label} (by
    filter_upwards [D.prefix_class] with n hn
    refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right hlm (Nat.cast_nonneg n)), ?_⟩
    intro z hz hz₀ hzm
    exact Finset.mem_singleton.mpr (hn.2 z hz (lt_of_le_of_lt (Nat.zero_le _) hz₀)
      (hzm.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n))))))
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using h

/-- The donor span pays for the entire generator gap, even when its step exceeds one. -/
theorem UpperPackingDonor.span_gap (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) {β B : ℝ} (ha : 0 ≤ a) (haβ : a ≤ β) (hβB : β ≤ B)
    (hp : B - a < P (s - 3 * a))
    (hhole : ∀ᶠ n in U, ∀ z ∈ S n, ¬ (β * n ≤ z ∧ (z : ℝ) ≤ B * n)) :
    (D.step : ℝ) * P (s - 3 * a) + (B - β) ≤ D.top - a := by
  have hsite := profile_sub_le hP.toIsProfile D.least_le
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hb : B ≤ D.top := by linarith [D.mass]
  have hflat := upperPacking_flat hP ha haβ hβB hhole
  have hlo := D.layer hP ha haβ (hβB.trans (hb.trans D.top_le))
  have hhi := D.layer hP (ha.trans (haβ.trans hβB)) hb D.top_le
  linear_combination hlo + hhi +
    (D.step : ℝ) * hzero - (D.step : ℝ) * hflat - (D.step : ℝ) * D.mass

/-- Donor branches with product at least four fit under the quarter-span arm. -/
theorem UpperPackingDonor.wide (D : UpperPackingDonor U S P a s)
    (hp : 0 ≤ P (s - 3 * a)) (hd : 4 ≤ D.step * D.parameter) :
    P (s - 3 * a) ≤ (s - 4 * a) / 4 ∧ a + 4 * P (s - 3 * a) ≤ D.top := by
  have hd' : (4 : ℝ) ≤ D.step * D.parameter := by exact_mod_cast hd
  have h := mul_le_mul_of_nonneg_right hd' hp
  exact ⟨by linarith [D.span_lower, D.top_le], by linarith [D.span_lower]⟩

/-- The compatible ninth block excludes the step-three, parameter-one donor. -/
theorem UpperPackingDonor.stepThree_false (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hd : D.step = 3) (hk : D.parameter = 1) (hp : 0 < P (s - 3 * a))
    (hleft : 9 * a + 2 * (s - 4 * a) < 1)
    (hright : 1 < 9 * a + 27 * P (s - 3 * a)) : False := by
  have hl : D.left 9 < 1 := by
    norm_num [UpperPackingDonor.left, hd, hk]
    linarith [D.top_le]
  have hr := D.no_straddle hP h420 (by rw [hd]; decide) (h := 9)
    (by rw [hd]; decide) (by rw [hk]; decide) hl
  norm_num [UpperPackingDonor.right, hd, hk] at hr
  have hspan := D.span_lower
  norm_num [hd, hk] at hspan
  linarith

/-- The parameter-two unit donor lies below the upper endpoint of its ninth block. -/
theorem UpperPackingDonor.unitTwo (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hd : D.step = 1) (hk : D.parameter = 2)
    (h₉ : 9 * a + 2 * (s - 4 * a) < 1) :
    P (s - 3 * a) ≤ (s - 4 * a) / 2 ∧
      P (s - 3 * a) ≤ (1 - 9 * a) / 16 ∧ a + 2 * P (s - 3 * a) ≤ D.top := by
  have hwidth := D.span_lower
  have hupper := D.span_upper
  norm_num [hd, hk] at hwidth hupper
  have hsite := D.top_le
  have hl : D.left 9 < 1 := by
    norm_num [UpperPackingDonor.left, hd, hk]
    linarith
  have hr := D.no_straddle hP h420 (by rw [hd]; exact one_dvd _) (h := 9)
    (by rw [hd]; exact one_dvd _) (by rw [hk]; decide) hl
  norm_num [UpperPackingDonor.right, hd, hk] at hr
  exact ⟨by linarith, by linarith, by linarith⟩

/-- At step one and parameter three the ninth block leaves the two affine branches
used in the upper packing certificate. -/
theorem UpperPackingDonor.unitThree (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hd : D.step = 1) (hk : D.parameter = 3) :
    P (s - 3 * a) ≤ (s - 4 * a) / 3 ∧
      ((P (s - 3 * a) ≤ (9 * a + 6 * (s - 4 * a) - 1) / 12 ∧
        (1 - 3 * a + 12 * P (s - 3 * a)) / 6 ≤ D.top) ∨
       (P (s - 3 * a) ≤ (1 - 9 * a) / 21 ∧ a + 3 * P (s - 3 * a) ≤ D.top)) := by
  have hwidth := D.span_lower
  norm_num [hd, hk] at hwidth
  have hsite := D.top_le
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt 1 (D.left 9) with h | h
  · norm_num [UpperPackingDonor.left, hd, hk] at h
    exact Or.inl ⟨by linarith, by linarith⟩
  · have hr := D.no_straddle hP h420 (by rw [hd]; exact one_dvd _) (h := 9)
      (by rw [hd]; exact one_dvd _) (by rw [hk]; decide) h
    norm_num [UpperPackingDonor.right, hd, hk] at hr
    exact Or.inr ⟨by linarith, by linarith⟩

/-- The even eight- and tenfold blocks give the ordinary step-two, parameter-one caps. -/
theorem UpperPackingDonor.stepTwo (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hd : D.step = 2) (hk : D.parameter = 1) {g : ℝ}
    (hgap : 2 * P (s - 3 * a) + g ≤ D.top - a) (hg : 0 ≤ g)
    (h8 : 8 * a + (s - 4 * a) < 1) (h10 : 1 < 10 * (a + 2 * P (s - 3 * a))) :
    P (s - 3 * a) ≤ (s - 4 * a - g) / 2 ∧
      P (s - 3 * a) ≤ (1 - 8 * a - 6 * g) / 16 ∧
      P (s - 3 * a) ≤ (22 * a - 2) / 16 ∧
      a + 2 * P (s - 3 * a) + g ≤ D.top := by
  have hupper := D.span_upper
  norm_num [hd, hk] at hupper
  have hsite := D.top_le
  have hl₈ : D.left 8 < 1 := by
    norm_num [UpperPackingDonor.left, hd, hk]
    linarith
  have hr₈ := D.no_straddle hP h420 (by rw [hd]; decide) (h := 8)
    (by rw [hd]; decide) (by rw [hk]; decide) hl₈
  have hl₁₀ : 1 ≤ D.left 10 := by
    by_contra! h
    have hr := D.no_straddle hP h420 (by rw [hd]; decide) (h := 10)
      (by rw [hd]; decide) (by rw [hk]; decide) h
    norm_num [UpperPackingDonor.right, hd, hk] at hr
    linarith
  norm_num [UpperPackingDonor.right, hd, hk] at hr₈
  norm_num [UpperPackingDonor.left, hd, hk] at hl₁₀
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- An even minimum rules out the step-two branch under the early parity gate. -/
theorem UpperPackingDonor.stepTwo_even_false (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hd : D.step = 2) (hk : D.parameter = 1) (hzero : D.label = 0) {r g : ℝ}
    (hgap : 2 * P (s - 3 * a) + g ≤ D.top - a)
    (h₉ : 9 * a + (s - 4 * a) < 1)
    (hr : (1 - 9 * a - 7 * g) / 18 ≤ r) (hp : r < P (s - 3 * a)) : False := by
  have hspan := D.span_upper
  norm_num [hd, hk] at hspan
  have hclass : ∀ᶠ n : ℕ in U, (n : ZMod D.step) = (9 : ℕ) * D.label :=
    h420.mono fun n hn => by
      rw [hzero, mul_zero]
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      rw [hd]
      exact (by decide : 2 ∣ 420).trans hn
  have hleft : D.left 9 < 1 := by
    norm_num [UpperPackingDonor.left, hd, hk]
    linarith [D.top_le]
  have hright := D.no_straddle_compatible hP hclass (by rw [hk]; decide) hleft
  norm_num [UpperPackingDonor.right, hd, hk] at hright
  linarith

/-- A nonzero donor label at step two makes the minimum and short donor odd. -/
theorem UpperPackingDonor.stepTwo_odd_data (D : UpperPackingDonor U S P a s)
    (hd : D.step = 2) (hnz : D.label ≠ 0) :
    (∀ᶠ n in U, Odd (leastPositive (S n))) ∧
      ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ ⌊(s - 3 * a) * n⌋₊ → Odd z := by
  have hodd {z : ℕ} (hz : (z : ZMod D.step) = D.label) : Odd z := by
    apply Nat.not_even_iff_odd.mp
    intro heven
    have hzero : (z : ZMod D.step) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      (by rw [hd]; exact even_iff_two_dvd.mp heven)
    exact hnz (hz.symm.trans hzero)
  exact ⟨D.prefix_class.mono fun _ hn => hodd hn.1,
    D.prefix_class.mono fun _ hn z hz hz₀ hzt => hodd (hn.2 z hz hz₀ hzt)⟩

/-- The projected donor count eliminates surplus triples in the odd step-two branch. -/
theorem UpperPackingDonor.stepTwo_odd_triple_zero (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (hd : D.step = 2) (hnz : D.label ≠ 0)
    {r deficit : ℝ} (ha : 0 ≤ a) (hp : r < P (s - 3 * a))
    (hgate : 5 * (s - 4 * a) / 27 ≤ r)
    (hsupport : deficit = 0 ∨
      ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k) :
    deficit = 0 := by
  rcases hsupport with h | ⟨e, k, he, hrank, h⟩
  · exact h
  · obtain ⟨hmin, hpar⟩ := D.stepTwo_odd_data hd hnz
    have hc := h.oddMass_le hP (by omega) ha D.least_le D.top_le D.mass hmin hpar
    have he' : (9 : ℝ) ≤ e := by exact_mod_cast he
    have hrank' : (3 : ℝ) * k ≤ e + 1 := by exact_mod_cast hrank
    have hW : 0 ≤ s - 4 * a := by linarith [D.least_le, D.top_le]
    have hk : (k : ℝ) ≤ (10 / 27 : ℝ) * e := by linarith
    have hmul := mul_le_mul_of_nonneg_right hk hW
    have hwidth := mul_le_mul_of_nonneg_left (show D.top - a ≤ s - 4 * a by linarith [D.top_le])
      (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    have hbad := mul_lt_mul_of_pos_left (hgate.trans_lt hp) (show (0 : ℝ) < 2 * e by linarith)
    exfalso
    nlinarith only [hc, hmul, hwidth, hbad]

/-- The projected donor count eliminates surplus five-slot arms in the odd step-two branch. -/
theorem UpperPackingDonor.stepTwo_odd_five_false (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (hd : D.step = 2) (hnz : D.label ≠ 0)
    {r : ℝ} {e k : ℕ} (ha : 0 ≤ a) (hp : r < P (s - 3 * a))
    (hgate : 2 * (s - 4 * a) / 15 ≤ r) (he : 9 ≤ e) (hrank : 5 * k ≤ e + 3)
    (hsupport : ShortUpperPackingSupport U S a s e k) : False := by
  obtain ⟨hmin, hpar⟩ := D.stepTwo_odd_data hd hnz
  have hc := hsupport.oddMass_le hP (by omega) ha D.least_le D.top_le D.mass hmin hpar
  have he' : (9 : ℝ) ≤ e := by exact_mod_cast he
  have hrank' : (5 : ℝ) * k ≤ e + 3 := by exact_mod_cast hrank
  have hW : 0 ≤ s - 4 * a := by linarith [D.least_le, D.top_le]
  have hk : (k : ℝ) ≤ (4 / 15 : ℝ) * e := by linarith
  have hmul := mul_le_mul_of_nonneg_right hk hW
  have hwidth := mul_le_mul_of_nonneg_left (show D.top - a ≤ s - 4 * a by linarith [D.top_le])
    (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hbad := mul_lt_mul_of_pos_left (hgate.trans_lt hp) (show (0 : ℝ) < 2 * e by linarith)
  nlinarith only [hc, hmul, hwidth, hbad]

/-- The fourfold parity block covers the shell once the unsaturated score forces enough mass. -/
theorem UpperPackingDonor.stepTwo_shell_false (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hd : D.step = 2) (hk : D.parameter = 1) {B g u₀ : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 4 / 9) (hex : B < P s) (hanchor : P (4 / 9) ≤ 1 / 9)
    (hgap : 2 * P (s - 3 * a) + g ≤ D.top - a) (h₈ : 8 * a + (s - 4 * a) < 1)
    (hfloor : u₀ ≤ P (s - 3 * a)) (hL : (1 + 4 * a - 16 * u₀) / 3 ≤ s)
    (hR : 4 / 9 ≤ 4 * a + 8 * u₀ + 2 * g)
    (hQ : 1 / 9 ≤ B + (4 / 9 - s) / 2) : False := by
  have hspan := D.span_upper
  norm_num [hd, hk] at hspan
  have hleft₈ : D.left 8 < 1 := by
    norm_num [UpperPackingDonor.left, hd, hk]
    linarith [D.top_le]
  have hright₈ := D.no_straddle hP h420 (h := 8) (by rw [hd]; decide)
    (by rw [hd]; decide) (by rw [hk]; decide) hleft₈
  norm_num [UpperPackingDonor.right, hd, hk] at hright₈
  have hleft₄ : D.left 4 ≤ s := by
    norm_num [UpperPackingDonor.left, hd, hk]
    linarith
  have hright₄ : 4 / 9 ≤ D.right 4 := by
    norm_num [UpperPackingDonor.right, hd, hk]
    linarith
  have hlt : s < 4 / 9 := by
    by_contra! h
    have heq : s = 4 / 9 := le_antisymm hs₁ h
    rw [heq] at hex hQ
    linarith
  let ε := min ((P s - B) / 2) ((4 / 9 - s) / 3)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε₁ : ε ≤ (P s - B) / 2 := min_le_left _ _
  have hε₂ : ε ≤ (4 / 9 - s) / 3 := min_le_right _ _
  obtain ⟨A, Z, hA, hZ, hfill⟩ := D.blocks 4 (by rw [hk]; decide)
  have hfilled := A5.profile_add_le_of_fill hP.toIsProfile (d := D.step) D.step_pos
    (s := s + ε) (t := 4 / 9 - ε) (by linarith) (by linarith) hA hZ
    (show D.left 4 < s + ε by linarith only [hleft₄, hε])
    (show 4 / 9 - ε < D.right 4 by linarith only [hright₄, hε]) hfill
  rw [hd, Nat.cast_ofNat] at hfilled
  have hlo := profile_monotone hP.toIsProfile (show s ≤ s + ε by linarith)
  have hhi := profile_monotone hP.toIsProfile (show 4 / 9 - ε ≤ 4 / 9 by linarith)
  linarith

/-- The early parity regime excludes step two once both repeated triples and the five-slot word
supply their short supports. -/
theorem UpperPackingDonor.stepTwo_parity_false (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hd : D.step = 2) (hk : D.parameter = 1) {B g d₁ d₂ f : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hs' : s ≤ 4 / 9) (hex : B < P s) (hanchor : P (4 / 9) ≤ 1 / 9)
    (hp : B - a < P (s - 3 * a)) (hgap : 2 * P (s - 3 * a) + g ≤ D.top - a)
    (h₉ : 9 * a + (s - 4 * a) < 1) (h₈ : 8 * a + (s - 4 * a) < 1)
    (heven : (1 - 9 * a - 7 * g) / 18 ≤ B - a)
    (htriple : 5 * (s - 4 * a) / 27 ≤ B - a) (hfive : 2 * (s - 4 * a) / 15 ≤ B - a)
    (hL : (1 + 4 * a - 16 * ((16 * B - 15 * a - 12 * packingTrim s a) / 13)) / 3 ≤ s)
    (hR : 4 / 9 ≤ 4 * a + 8 * ((16 * B - 15 * a - 12 * packingTrim s a) / 13) + 2 * g)
    (hQ : 1 / 9 ≤ B + (4 / 9 - s) / 2)
    (hU : d₁ = 0 ∨ ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k)
    (hV : d₂ = 0 ∨ ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k)
    (hF : f = a ∨ ∃ e k : ℕ, 9 ≤ e ∧ 5 * k ≤ e + 3 ∧ ShortUpperPackingSupport U S a s e k)
    (hscore : d₁ = 0 → d₂ = 0 → f = a →
      P s ≤ 13 * P (s - 3 * a) / 16 + 15 * a / 16 + 3 * packingTrim s a / 4) : False := by
  by_cases hzero : D.label = 0
  · exact D.stepTwo_even_false hP h420 hd hk hzero hgap h₉ heven hp
  have hd₁ := D.stepTwo_odd_triple_zero hP hd hzero ha hp htriple hU
  have hd₂ := D.stepTwo_odd_triple_zero hP hd hzero ha hp htriple hV
  have hf : f = a := by
    rcases hF with h | ⟨e, j, he, hRank, hSupport⟩
    · exact h
    · exact (D.stepTwo_odd_five_false hP hd hzero ha hp hfive he hRank hSupport).elim
  have hu₀ : (16 * B - 15 * a - 12 * packingTrim s a) / 13 ≤ P (s - 3 * a) := by
    linarith [hscore hd₁ hd₂ hf]
  exact D.stepTwo_shell_false hP h420 hd hk hs hs' hex hanchor hgap h₈ hu₀ hL hR hQ

/-- The two compatible upper blocks constrain the ordinary unit donor. -/
theorem UpperPackingDonor.unitOne (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hd : D.step = 1) (hk : D.parameter = 1) {B g : ℝ}
    (hgap : P (s - 3 * a) + g ≤ D.top - a) (hg : 0 ≤ g) (hp : B - a < P (s - 3 * a))
    (h9 : 9 * a + 2 * (s - 4 * a) < 1) (h10 : 1 < 10 * B) :
    D.right 9 ≤ 1 ∧
      P (s - 3 * a) ≤ (1 - 9 * a - 7 * g) / 9 ∧
      P (s - 3 * a) ≤ (26 * a - 5 / 2) / 9 ∧
      a + P (s - 3 * a) + g ≤ D.top := by
  have hupper := D.span_upper
  norm_num [hd, hk] at hupper
  have hsite := D.top_le
  have hl₉ : D.left 9 < 1 := by
    norm_num [UpperPackingDonor.left, hd, hk]
    linarith
  have hr₉ := D.no_straddle hP h420 (by rw [hd]; decide) (h := 9)
    (by rw [hd]; decide) (by rw [hk]; decide) hl₉
  have hl₁₀ : 1 ≤ D.left 10 := by
    by_contra! h
    have hr := D.no_straddle hP h420 (by rw [hd]; decide) (h := 10)
      (by rw [hd]; decide) (by rw [hk]; decide) h
    norm_num [UpperPackingDonor.right, hd, hk] at hr
    linarith
  refine ⟨hr₉, ?_, ?_, by linarith⟩
  all_goals
    norm_num [UpperPackingDonor.right, hd, hk] at hr₉
    norm_num [UpperPackingDonor.left, hd, hk] at hl₁₀
    linarith

/-- The unit branch's ninth block caps the physical width of its projected donor. -/
theorem UpperPackingDonor.unitOne_span (D : UpperPackingDonor U S P a s)
    (hd : D.step = 1) (hk : D.parameter = 1) {r : ℝ}
    (hp : r ≤ P (s - 3 * a)) (h9 : D.right 9 ≤ 1) :
    D.top - a ≤ (1 - 9 * a - 2 * r) / 7 := by
  norm_num [UpperPackingDonor.right, hd, hk] at h9
  linarith

/-- Under the sharp unit-one gate, a projected triple surplus is impossible. -/
theorem UpperPackingDonor.unitOne_triple_zero (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (hd : D.step = 1) (hk : D.parameter = 1)
    {r deficit : ℝ} (ha : 0 ≤ a) (hp : r < P (s - 3 * a)) (h9 : D.right 9 ≤ 1)
    (hsharp : 10 * (1 - 9 * a - 2 * r) / 189 ≤ r)
    (hsupport : deficit = 0 ∨
      ∃ e k : ℕ, 9 ≤ e ∧ 3 * k ≤ e + 1 ∧ ShortUpperPackingSupport U S a s e k) :
    deficit = 0 := by
  rcases hsupport with h | ⟨e, k, he, hrank, h⟩
  · exact h
  · have hmass := h.unitTriple_le hP he hrank ha D.least_le D.top_le D.mass
    have hspan := D.unitOne_span hd hk hp.le h9
    linarith

/-- The same unit-one gate excludes every finite five-slot surplus arm. -/
theorem UpperPackingDonor.unitOne_five_false (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (hd : D.step = 1) (hk : D.parameter = 1)
    {r : ℝ} {e j : ℕ} (ha : 0 ≤ a) (hp : r < P (s - 3 * a)) (h9 : D.right 9 ≤ 1)
    (hsharp : 10 * (1 - 9 * a - 2 * r) / 189 ≤ r) (he : 9 ≤ e) (hrank : 5 * j ≤ e + 3)
    (hsupport : ShortUpperPackingSupport U S a s e j) : False := by
  have hmass := hsupport.unitFive_le hP he hrank ha D.least_le D.top_le D.mass
  have hspan := D.unitOne_span hd hk hp.le h9
  linarith [D.least_le]

/-- In the unit donor, the fourfold interval must miss part of the shell above
the moving cutoff. The three ways this can occur give the anchor arms. -/
theorem UpperPackingDonor.unitOne_anchor (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (hd : D.step = 1) (hk : D.parameter = 1)
    {B g : ℝ} (hs : 0 ≤ s) (hQ : B ≤ 1 / 9) (hroom : 1 / 9 - B ≤ 4 / 9 - s)
    (hex : B < P s) (hanchor : P (4 / 9) ≤ 1 / 9)
    (hgap : P (s - 3 * a) + g ≤ D.top - a) (h9 : D.right 9 ≤ 1) :
    P (s - 3 * a) ≤ (s + (1 / 9 - B) - 4 * a - 2 * g) / 4 ∨
      P (s - 3 * a) ≤ (10 * a + 2 - 7 * (4 / 9 - (1 / 9 - B))) / 18 ∨
      P (s - 3 * a) ≤ (1 / 9 - B) / 4 := by
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := h
  let Q := 1 / 9 - B
  let lo := max s (D.left 4)
  let hi := min (4 / 9) (D.right 4)
  have hleft : D.left 4 < 4 / 9 - Q := by
    norm_num [UpperPackingDonor.left, hd, hk]
    norm_num [UpperPackingDonor.right, hd, hk] at h9
    dsimp [Q]
    linarith only [h₂, h9]
  have hright : s + Q < D.right 4 := by
    norm_num [UpperPackingDonor.right, hd, hk]
    dsimp [Q]
    linarith only [h₁, hgap]
  have hwidth : Q < D.right 4 - D.left 4 := by
    norm_num [UpperPackingDonor.right, UpperPackingDonor.left, hd, hk]
    dsimp [Q]
    linarith only [h₃]
  have hfit : lo + Q ≤ hi := by
    dsimp [lo, hi]
    rcases le_total s (D.left 4) with h | h
    · rw [max_eq_right h]
      exact le_min (by linarith) (by linarith)
    · rw [max_eq_left h]
      exact le_min (by dsimp [Q]; linarith only [hroom]) hright.le
  let ε := min ((P s - B) / 4) ((hi - lo) / 3)
  by_cases hnonpos : hi ≤ lo
  · have hzero : s = 4 / 9 := by
      have hQ₀ : 0 ≤ Q := by dsimp [Q]; linarith
      have : Q = 0 := by linarith
      dsimp [lo, hi] at hnonpos
      rcases le_total s (D.left 4) with hu | hu
      · rw [max_eq_right hu] at hnonpos
        rcases le_total (4 / 9 : ℝ) (D.right 4) with hv | hv
        · rw [min_eq_left hv] at hnonpos; linarith
        · rw [min_eq_right hv] at hnonpos; linarith
      · rw [max_eq_left hu] at hnonpos
        rcases le_total (4 / 9 : ℝ) (D.right 4) with hv | hv
        · rw [min_eq_left hv] at hnonpos; linarith
        · rw [min_eq_right hv] at hnonpos; linarith
    rw [hzero] at hex
    linarith
  have hpos : lo < hi := lt_of_not_ge hnonpos
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε₁ : ε ≤ (P s - B) / 4 := min_le_left _ _
  have hε₂ : ε ≤ (hi - lo) / 3 := min_le_right _ _
  have hlo : s ≤ lo := le_max_left _ _
  have hhi : hi ≤ 4 / 9 := min_le_left _ _
  obtain ⟨A, Z, hA, hZ, hfill⟩ := D.blocks 4 (by rw [hk]; decide)
  have hfilled := A5.profile_add_le_of_fill hP.toIsProfile (d := D.step) D.step_pos
    (s := lo + ε) (t := hi - ε) (by linarith)
    (by linarith) hA hZ
    (show D.left 4 < lo + ε by have := le_max_right s (D.left 4); linarith)
    (show hi - ε < D.right 4 by have := min_le_right (4 / 9 : ℝ) (D.right 4); linarith) hfill
  rw [hd, Nat.cast_one, div_one] at hfilled
  have hp₁ := profile_monotone hP.toIsProfile (show s ≤ lo + ε by linarith)
  have hp₂ := profile_monotone hP.toIsProfile (show hi - ε ≤ 4 / 9 by linarith)
  dsimp [Q] at hfit
  linarith

/-- The affine donor caps for the ordinary step-two cells, including the corner K. -/
inductive UpperPackingBranch (s a B β u : ℝ) (unitOK stepTwoOK : Prop) : ℝ → Prop
  | wide (hu : u ≤ (s - 4 * a) / 4) : UpperPackingBranch s a B β u unitOK stepTwoOK (a + 4 * u)
  | unitTwo (hu : u ≤ (s - 4 * a) / 2) (h9 : u ≤ (1 - 9 * a) / 16) :
      UpperPackingBranch s a B β u unitOK stepTwoOK (a + 2 * u)
  | unitThreeLeft (hu : u ≤ (s - 4 * a) / 3)
      (h9 : u ≤ (9 * a + 6 * (s - 4 * a) - 1) / 12) :
      UpperPackingBranch s a B β u unitOK stepTwoOK ((1 - 3 * a + 12 * u) / 6)
  | unitThreeRight (hu : u ≤ (s - 4 * a) / 3) (h9 : u ≤ (1 - 9 * a) / 21) :
      UpperPackingBranch s a B β u unitOK stepTwoOK (a + 3 * u)
  | stepTwo (valid : stepTwoOK) (hu : u ≤ (s - 4 * a - (B - β)) / 2)
      (h8 : u ≤ (1 - 8 * a - 6 * (B - β)) / 16) (h10 : u ≤ (22 * a - 2) / 16) :
      UpperPackingBranch s a B β u unitOK stepTwoOK (a + 2 * u + (B - β))
  | unitOne (valid : unitOK) (h9 : u ≤ (1 - 9 * a - 7 * (B - β)) / 9) (h10 : u ≤ (26 * a - 5 / 2) / 9)
      (hQ : u ≤ (s + (1 / 9 - B) - 4 * a - 2 * (B - β)) / 4 ∨
        u ≤ (10 * a + 2 - 7 * (4 / 9 - (1 / 9 - B))) / 18 ∨ u ≤ (1 / 9 - B) / 4) :
      UpperPackingBranch s a B β u unitOK stepTwoOK (a + u + (B - β))

/-- The corner uses unrestricted unit and step-two branches. -/
abbrev OrdinaryUpperPackingBranch (s a B β u : ℝ) :=
  UpperPackingBranch s a B β u True True

/-- The donor selector enforces the unit and step-two options at their physical branches. -/
theorem upperPacking_selectBranch (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {B β : ℝ}
    (ha : 0 ≤ a) (haβ : a ≤ β) (hβB : β ≤ B) (hs : 0 ≤ s)
    (hr : B - a < P (s - 3 * a)) (hex : B < P s)
    (hhole : ∀ᶠ n in U, ∀ z ∈ S n, ¬ (β * n ≤ z ∧ (z : ℝ) ≤ B * n))
    (h₈ : 8 * a + (s - 4 * a) < 1) (h₉ : 9 * a + 2 * (s - 4 * a) < 1)
    (h₉₃ : 1 < 9 * a + 27 * (B - a)) (h₁₀₂ : 1 < 10 * (a + 2 * (B - a))) (h₁₀ : 1 < 10 * B)
    (hQ : B ≤ 1 / 9) (hroom : 1 / 9 - B ≤ 4 / 9 - s) (hanchor : P (4 / 9) ≤ 1 / 9)
    {unitOK stepTwoOK : Prop}
    (hunit : D.step = 1 → D.parameter = 1 → D.right 9 ≤ 1 → unitOK)
    (hstep : D.step = 2 → D.parameter = 1 → 2 * P (s - 3 * a) + (B - β) ≤ D.top - a → stepTwoOK) :
    ∃ b ≤ D.top, UpperPackingBranch s a B β (P (s - 3 * a)) unitOK stepTwoOK b := by
  have hp : 0 < P (s - 3 * a) := lt_of_le_of_lt (sub_nonneg.mpr (haβ.trans hβB)) hr
  have hgap := D.span_gap hP ha haβ hβB hr hhole
  have hg := sub_nonneg.mpr hβB
  by_cases hW : 4 ≤ D.step * D.parameter
  · obtain ⟨hu, hb⟩ := D.wide hp.le hW
    exact ⟨_, hb, .wide hu⟩
  have hd : D.step ≤ 3 := by
    have h := Nat.mul_le_mul_left D.step D.parameter_pos
    omega
  have hk : D.parameter ≤ 3 := by
    have h := Nat.mul_le_mul_right D.parameter D.step_pos
    omega
  have smallCases (d k : ℕ) (hd₀ : 1 ≤ d) (hd : d ≤ 3) (hk₀ : 1 ≤ k) (hk : k ≤ 3)
      (hdk : ¬ 4 ≤ d * k) :
      (d = 1 ∧ k = 1) ∨ (d = 1 ∧ k = 2) ∨ (d = 1 ∧ k = 3) ∨
        (d = 2 ∧ k = 1) ∨ (d = 3 ∧ k = 1) := by
    interval_cases d <;> interval_cases k <;> omega
  have htype := smallCases D.step D.parameter D.step_pos hd D.parameter_pos hk hW
  rcases htype with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · rw [hd, Nat.cast_one, one_mul] at hgap
    obtain ⟨h9, hu, hu', hb⟩ := D.unitOne hP h420 hd hk hgap hg hr h₉ h₁₀
    exact ⟨_, hb, .unitOne (hunit hd hk h9) hu hu' (D.unitOne_anchor hP hd hk hs hQ hroom hex hanchor hgap h9)⟩
  · obtain ⟨hu, h9, hb⟩ := D.unitTwo hP h420 hd hk h₉
    exact ⟨_, hb, .unitTwo hu h9⟩
  · obtain ⟨hu, ⟨h9, hb⟩ | ⟨h9, hb⟩⟩ := D.unitThree hP h420 hd hk
    · exact ⟨_, hb, .unitThreeLeft hu h9⟩
    · exact ⟨_, hb, .unitThreeRight hu h9⟩
  · rw [hd, Nat.cast_ofNat] at hgap
    obtain ⟨hu, h8, h10, hb⟩ := D.stepTwo hP h420 hd hk hgap hg h₈ (by linarith only [h₁₀₂, hr])
    exact ⟨_, hb, .stepTwo (hstep hd hk hgap) hu h8 h10⟩
  · exact (D.stepThree_false hP h420 hd hk hp h₉ (by linarith)).elim

/-- The ordinary donor selector uses only the actual span, its generator hole and compatible blocks. -/
theorem upperPacking_ordinaryBranch (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {B β : ℝ}
    (ha : 0 ≤ a) (haβ : a ≤ β) (hβB : β ≤ B) (hs : 0 ≤ s)
    (hr : B - a < P (s - 3 * a)) (hex : B < P s)
    (hhole : ∀ᶠ n in U, ∀ z ∈ S n, ¬ (β * n ≤ z ∧ (z : ℝ) ≤ B * n))
    (h₈ : 8 * a + (s - 4 * a) < 1) (h₉ : 9 * a + 2 * (s - 4 * a) < 1)
    (h₉₃ : 1 < 9 * a + 27 * (B - a)) (h₁₀₂ : 1 < 10 * (a + 2 * (B - a))) (h₁₀ : 1 < 10 * B)
    (hQ : B ≤ 1 / 9) (hroom : 1 / 9 - B ≤ 4 / 9 - s) (hanchor : P (4 / 9) ≤ 1 / 9) :
    ∃ b ≤ D.top, OrdinaryUpperPackingBranch s a B β (P (s - 3 * a)) b :=
  upperPacking_selectBranch D hP h420 ha haβ hβB hs hr hex hhole h₈ h₉ h₉₃ h₁₀₂ h₁₀ hQ hroom hanchor
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)

/-- The upper packing cells with ordinary step two need only the arithmetic
score and the physical generator cap. This includes all twenty corner cells. -/
theorem profile_le_upperPacking_ordinary (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : 1 / 60 ≤ a)
    (G : UpperPackingGates s a ((5 * s - 1) / 11) ((24 * s - 7) / 33))
    {m : ℕ} (hm : 0 < m) (horder : W26OrderBound U S s a m)
    (h₃ : 3 * s - 3 * a ≤ 1 + a) (h₄ : 4 * s ≤ 1 + 8 * a)
    (hW26 : a + (max 0 (4 * s - 1 - 7 * a) / 2 + (s - 4 * a)) / m ≤ (5 * s - 1) / 11)
    (h₈ : 8 * a + (s - 4 * a) < 1) (h₉ : 9 * a + 2 * (s - 4 * a) < 1)
    (h₉₃ : 1 < 9 * a + 27 * ((5 * s - 1) / 11 - a))
    (h₁₀₂ : 1 < 10 * (a + 2 * ((5 * s - 1) / 11 - a))) (h₁₀ : 1 < 10 * ((5 * s - 1) / 11))
    (hperiod : (5 * s - 1) / 11 < P s → ∀ (y : ℕ → ℕ) (Y : ℝ),
      IsActualPeriod U S y Y → (24 * s - 7) / 33 ≤ Y → Y ≤ (5 * s - 1) / 11 →
      WindowPairCapUpTo P Y s)
    (hscore : ∀ u b₀ d f : ℝ, (5 * s - 1) / 11 - a < u →
      OrdinaryUpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) u b₀ →
      UpperPackingDeficit s a u d → UpperPackingArm s a u ((24 * s - 7) / 33) ((5 * s - 1) / 11) f →
      13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b₀ ≤ (5 * s - 1) / 11) :
    P s ≤ (5 * s - 1) / 11 := by
  have h420 := hclass.mono fun _ h => h.1
  apply profile_le_upperPacking_ramp hP h420 hs₀ hs₁ ha₀ G hm horder h₃ h₄ hW26 hperiod ?_ hscore
  intro hex hu D
  exact upperPacking_ordinaryBranch D hP h420 (by linarith) G.least G.gap (by linarith) hu hex
    (eventually_notMem_hole_of_interval hP hs₀ hs₁ ha₀ hex (hperiod hex)) h₈ h₉ h₉₃ h₁₀₂ h₁₀
    (by linarith) (by linarith) (upperPacking_fourNinths hP hclass (by linarith) (by linarith [G.four]))

end Erdos361.Row24
