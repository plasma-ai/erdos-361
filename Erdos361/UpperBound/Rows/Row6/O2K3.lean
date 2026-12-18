module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Rows.Row6.O2K3Certificate
import Erdos361.UpperBound.Rows.Row6.O2K3Words
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The parameter-three donor on the lower middle O2 band

The eighth and ninth Lev blocks give the affine constraints. A four-slot donor word and
two triples within the purity budget give the same bound on all five lower cells.
-/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Purity above the donor top gives the triple bound at the endpoint of the budget. -/
private theorem o2_k3_purity_triple (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha : 0 < a) {b : ℝ} (hab : a ≤ b) (hb : b < 1)
    (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hbud : u + v + w ≤ 1 + 2 * a - b) :
    windowMass P a u + windowMass P a v + windowMass P a w ≤ a := by
  by_contra! h
  let δ := windowMass P a u + windowMass P a v + windowMass P a w - a
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ε := min ((1 - b) / 2) δ
  have hε : 0 < ε := lt_min (by linarith) hδ
  have hε₁ : ε ≤ (1 - b) / 2 := min_le_left _ _
  have hε₂ : ε ≤ δ := min_le_right _ _
  have hbound := o1_purity_of_budget hP h420 (leastPositive_actualPeriod hP ha) ha
    (c := b + ε) (by linarith) (by linarith) (hstep _ (by linarith)) hu hv hw (by linarith)
  have hmax : max 0 ((u + v + w - 1 - 2 * a + (b + ε)) / 8) ≤ ε / 8 :=
    max_le (by linarith) (by linarith)
  dsimp [δ] at hε₂
  linarith

/-- Type `(1,3)` is excluded from `2/21` through `3071/32000`. -/
theorem profile_le_o2_of_one_three_low (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 3071 / 32000)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 3) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  let s : ℝ := 37 / 84
  have hs : s = 37 / 84 := rfl
  let p := P (s - 3 * a)
  let w := D.b - a
  have hw : w = D.b - a := rfl
  have ha : 0 < a := by linarith
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass ha₁ (by linarith) hexcess
  have hp : 0 < p := by dsimp [p, s]; linarith
  have hp' : 3 / 28 - a ≤ p := by dsimp [p, s]; linarith
  have hw₀ : 0 ≤ w := sub_nonneg.mpr D.b_ge
  have hW : w ≤ 37 / 84 - 4 * a := by
    change D.b - a ≤ (37 / 84 : ℝ) - 4 * a
    linarith only [D.b_le]
  have hspan₁ := D.span
  rw [hd, hk] at hspan₁
  norm_num at hspan₁
  change 3 * p ≤ w at hspan₁
  have hspan₂ : w ≤ 4 * p := by
    have h := D.span_hi
    norm_num [hd, hk] at h
    dsimp only [w, p, s]
    linarith only [h]
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 3 := hk
  have hno {h : ℕ} (hh : 6 ≤ h) :=
    D.toPrefixDonor.no_straddle_of_dvd hP (h := h)
      (by simpa only [hk', show 2 * 3 = 6 by rfl] using hh)
      (by rw [hd']; exact one_dvd _)
      (Filter.Eventually.of_forall fun n => by rw [hd']; exact one_dvd n)
  have hleft : D.toPrefixDonor.left 8 < 1 := by
    norm_num [A10.PrefixDonor.left, hd', hk']
    change 8 * a + 6 * w - 12 * p < 1
    linarith only [hW, hspan₂, ha₁]
  have hright : 1 < D.toPrefixDonor.right 9 := by
    norm_num [A10.PrefixDonor.right, hd', hk']
    change 1 < 9 * a + 3 * w + 12 * p
    linarith
  have h₈ := le_of_not_gt fun h => hno (h := 8) (by norm_num) ⟨hleft, h⟩
  have h₉ := le_of_not_gt fun h => hno (h := 9) (by norm_num) ⟨h, hright⟩
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₈ h₉
  change 8 * a + 2 * w + 12 * p ≤ 1 at h₈
  change 1 ≤ 9 * a + 6 * w - 12 * p at h₉
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have hstep := D.smallStep hP (by rw [hd]; norm_num)
  have hs₀ : 0 ≤ s := by rw [hs]; norm_num
  have hsa : 0 ≤ s - a := by rw [hs]; linarith only [ha₂]
  have htriple := o2_k3_purity_triple hP h420 ha D.b_ge (by linarith [D.b_le]) hstep
    (u := s) (v := s) (w := D.b) hs₀ hs₀ (by linarith [D.b_ge]) (by linarith)
  have hmiddle := o2_k3_purity_triple hP h420 ha D.b_ge (by linarith [D.b_le]) hstep
    (u := s - a) (v := s - a) (w := s - a) hsa hsa hsa (by linarith)
  have hword := o2_k3_word_four hP hclass ha D hd hk hp (u := s - 2 * a) (v := s - a)
    (by linarith) (by linarith) (by
      rw [hs]
      linarith only [ha₁])
  have hwz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (D.b - a) (by linarith)
  have hpb : P D.b = p := D.mass_eq.symm
  simp only [windowMass, hpb, hwz, sub_zero,
    show s - a - a = s - 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring] at htriple hmiddle hword
  have hsum : P s ≤ 19 * a / 18 + p / 2 := by
    change 3 * (P (s - 2 * a) - p) + (P (s - a) - P (s - 2 * a)) ≤ a at hword
    linarith only [htriple, hmiddle, hword]
  change 3 / 28 < P s at hexcess
  linarith only [hsum, hexcess, ha₂, h₈, h₉]

/-- The exact interval duals exclude type `(1,3)` between the lower and upper analytic bounds. -/
theorem profile_le_o2_of_one_three_mid (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 3071 / 32000 ≤ a) (ha₂ : a ≤ 25 / 252)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 3) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass (by linarith) (by linarith) hexcess
  have hspan₁ := D.span
  rw [hd, hk] at hspan₁
  norm_num at hspan₁
  have hspan₂ : D.b - a ≤ 4 * P (37 / 84 - 3 * a) := by
    have h := D.span_hi
    norm_num [hd, hk] at h
    linarith only [h]
  have hk' : D.toPrefixDonor.k = 3 := hk
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hclass' : ∀ᶠ n in U, D.toPrefixDonor.d ∣ n :=
    Filter.Eventually.of_forall fun n => by rw [hd']; exact one_dvd n
  have hno {h : ℕ} (hh : 6 ≤ h) :=
    D.toPrefixDonor.no_straddle_of_dvd hP (h := h) (by simpa [hk'] using hh)
      (by rw [hd']; exact one_dvd _) hclass'
  have hleft : D.toPrefixDonor.left 8 < 1 := by
    norm_num [A10.PrefixDonor.left, hd', hk']
    linarith [D.b_le]
  have hright : 1 < D.toPrefixDonor.right 9 := by
    norm_num [A10.PrefixDonor.right, hd', hk']
    linarith
  have h₈ := le_of_not_gt fun h => hno (h := 8) (by norm_num) ⟨hleft, h⟩
  have h₉ := le_of_not_gt fun h => hno (h := 9) (by norm_num) ⟨h, hright⟩
  norm_num [A10.PrefixDonor.right, A10.PrefixDonor.left, hd', hk'] at h₈ h₉
  have rows := o2_k3_rows hP hclass (by linarith) (by linarith) D hd hk hexcess
  exact hexcess.not_ge (o2_k3_certificate rows ha₁ ha₂ (by linarith) hspan₁ hspan₂
    (by linarith [D.b_le]) (by linarith only [h₈]) (by linarith only [h₉]))

end Erdos361.Row6
