module

public import Erdos361.UpperBound.Rows.Row24.PackingPrefix
import Erdos361.UpperBound.Anchors.A1.TwoGrowth
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: direct and shifted parameter-four growth rows -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row24

open Shared

private noncomputable def levMass (h : ℕ) (p w : ℝ) : ℝ :=
  p + ∑ i ∈ Finset.range (h - 1), min w (((i + 2 : ℕ) : ℝ) * p)

private theorem levMass_div (h : ℕ) (p w n : ℝ) (hn : 0 ≤ n) :
    levMass h (p / n) (w / n) = levMass h p w / n := by
  simp only [levMass, add_div, Finset.sum_div, ← mul_div_assoc, min_div_div_right hn]

private theorem levMass_le_card {X : Finset ℕ} {lo hi : ℕ} (hlo : lo ∈ X) (hhi : hi ∈ X)
    (hX : X ⊆ Finset.Icc lo hi) (hstep : differenceStep X lo = 1) (hcard : 3 ≤ X.card)
    {h : ℕ} (hh : 1 ≤ h) :
    levMass h X.card (hi - lo : ℕ) - (h : ℝ) ^ 2 ≤ (h • X).card := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases Nat.eq_zero_or_pos h with rfl | hp
    · norm_num [levMass]
    have hcount := A1.card_nsmul_add_min_le_cast hlo hhi hX hstep hcard h (h + 1) rfl
    have hprev := ih hp
    have hmore : levMass (h + 1) X.card (hi - lo : ℕ) =
        levMass h X.card (hi - lo : ℕ) + min ((hi - lo : ℕ) : ℝ) (((h + 1 : ℕ) : ℝ) * X.card) := by
      unfold levMass
      rw [show h + 1 - 1 = (h - 1) + 1 by omega, Finset.sum_range_succ]
      rw [show h - 1 + 2 = h + 1 by omega]
      ring
    rw [hmore]
    push_cast only [Nat.cast_add, Nat.cast_one] at hcount ⊢
    nlinarith only [hprev, hcount]

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- The limiting count of the sums of a donor before padding by the minimum. -/
private theorem levMass_le_profile (hP : StandingProfile U S P a) (D : PackingPrefix U S P a t)
    (hd : D.d = 1) (hp : 0 < P t) {h : ℕ} (hh : 1 ≤ h) :
    levMass h (P t) (D.b - a) ≤ P (h * D.b) - P (h * a) := by
  classical
  let X n := prefixMembers (S n) ⌊t * n⌋₊
  let lo n := leastPositive (S n)
  have hm : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := by
    simpa [X, card_prefixMembers, prefixDensity] using hP.tendsto t
  have hw : Tendsto (fun n => ((D.top n - lo n : ℕ) : ℝ) / n) U (𝓝 (D.b - a)) := by
    refine (D.top_limit.sub hP.scale).congr' ?_
    filter_upwards [D.members] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2 hn.1)).2, sub_div]
  have hleft : Tendsto (fun n => levMass h ((X n).card / (n : ℝ))
      (((D.top n - lo n : ℕ) : ℝ) / n)) U
      (𝓝 (levMass h (P t) (D.b - a))) := by
    unfold levMass
    exact hm.add (tendsto_finsetSum _ fun i _ => hw.min (hm.const_mul ((i + 2 : ℕ) : ℝ)))
  have hL : Tendsto (fun n => ((h * lo n : ℕ) : ℝ) / n) U (𝓝 (h * a)) := by
    simpa only [lo, Nat.cast_mul, mul_div_assoc] using hP.scale.const_mul (h : ℝ)
  have hR : Tendsto (fun n => ((h * D.top n : ℕ) : ℝ) / n) U (𝓝 (h * D.b)) := by
    simpa only [Nat.cast_mul, mul_div_assoc] using D.top_limit.const_mul (h : ℝ)
  have hU := profileAlongCutoffs U S P hP.toIsProfile _ _ hR
  have hL := profileAlongCutoffs U S P hP.toIsProfile _ _ hL
  have hE := (tendsto_const_div_atTop_nhds_zero_nat ((h : ℝ) ^ 2 + 1)).mono_left hP.le_atTop
  have hlim : levMass h (P t) (D.b - a) - 0 ≤ P (h * D.b) - P (h * a) := by
    refine le_of_tendsto_of_tendsto (hleft.sub hE) (hU.sub hL) ?_
    filter_upwards [D.members, D.step_const, eventually_block_large hP.le_atTop hm hp hw] with n hn hstep hcard
    have h₁ : lo n ∈ X n := hn.1
    have h₂ : D.top n ∈ X n := hn.2.1
    have hX : X n ⊆ Finset.Icc (lo n) (D.top n) := hn.2.2
    have hlohi := (Finset.mem_Icc.mp (hX h₁)).2
    let G := (Finset.Ioc (h * lo n) (h * D.top n)).filter (· ∈ S n)
    have hsub : h • X n ⊆ insert (h * lo n) G := by
      intro z hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_Icc.mp (Anchors.nsmul_subset_Icc hX h hz)
      rw [← Nat.mul_add, Nat.add_sub_of_le hlohi] at hz₂
      rcases eq_or_lt_of_le hz₁ with he | he
      · rw [← he]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨he, hz₂⟩,
          Anchors.mem_of_mem_nsmul (fun x hx => (mem_prefixMembers.mp hx).2) hz⟩)
    have hc : ((h • X n).card : ℝ) ≤ (G.card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le (h * lo n) G)
    have hg := levMass_le_card h₁ h₂ hX (hstep.trans hd) hcard.2.1 hh
    have hcount : semigroupPrefixCard (S n) (h * D.top n) =
        semigroupPrefixCard (S n) (h * lo n) + G.card :=
      semigroupPrefixCard_eq_add (S n) (Nat.mul_le_mul_left _ hlohi)
    have hg' : levMass h (X n).card (D.top n - lo n : ℕ) - ((h : ℝ) ^ 2 + 1) ≤ (G.card : ℝ) :=
      by linarith only [hg, hc]
    change levMass h ((X n).card / (n : ℝ)) (((D.top n - lo n : ℕ) : ℝ) / n) -
      ((h : ℝ) ^ 2 + 1) / n ≤
      ((semigroupPrefixCard (S n) (h * D.top n) : ℝ) / n) -
        ((semigroupPrefixCard (S n) (h * lo n) : ℝ) / n)
    rw [hcount, Nat.cast_add, levMass_div _ _ _ _ (Nat.cast_nonneg n), ← sub_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    linarith only [hg']
  simpa only [sub_zero] using hlim


/-- The least-period window mass is monotone in the cutoff. -/
theorem packingWindow_mono (hP : StandingProfile U S P a) (ha : 0 < a) :
    Monotone (windowMass P a) :=
  (windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha)).1

/-- For up to three copies, the parameter-four donor has the triangular growth bound. -/
theorem parameterFour_growth (hP : StandingProfile U S P a) (D : PackingPrefix U S P a t)
    (hd : D.d = 1) (hk : D.k = 4) (hp : 0 < P t) {h : ℕ} (hh : 1 ≤ h) (hh' : h ≤ 3) :
    ((h * (h + 1) / 2 : ℕ) : ℝ) * P t ≤ P (h * D.b) - P (h * a) := by
  have hspan : 4 * P t ≤ D.b - a := by have h := D.span; norm_num [hd, hk] at h; exact h
  have h₂ : min (D.b - a) (2 * P t) = 2 * P t := min_eq_right (by linarith)
  have h₃ : min (D.b - a) (3 * P t) = 3 * P t := min_eq_right (by linarith)
  have hcost : levMass h (P t) (D.b - a) = ((h * (h + 1) / 2 : ℕ) : ℝ) * P t := by
    interval_cases h <;> norm_num [levMass, Finset.sum_range_succ, h₂, h₃] <;> ring
  rw [← hcost]
  exact levMass_le_profile hP D hd hp hh

/-- Translating the preceding donor power by the least or greatest donor member
supplies either shifted growth row. -/
theorem parameterFour_half_growth (hP : StandingProfile U S P a) (ha : 0 < a)
    (D : PackingPrefix U S P a t) (hd : D.d = 1) (hk : D.k = 4) (hp : 0 < P t)
    {h : ℕ} (hh : 1 ≤ h) (hh' : h ≤ 2) :
    let cost := ((h * (h + 1) / 2 : ℕ) : ℝ) * P t
    cost ≤ P (h * D.b + a) - P ((h + 1 : ℕ) * a) ∧
      cost ≤ P ((h + 1 : ℕ) * D.b) - P (h * a + D.b) := by
  have hg := parameterFour_growth hP D hd hk hp hh (by omega : h ≤ 3)
  have hbot : 0 ≤ (h : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha.le
  have htop := mul_le_mul_of_nonneg_left D.b_ge (Nat.cast_nonneg (α := ℝ) h)
  have hl := growthLimit hP.toIsProfile (leastPositive_actualPeriod hP ha)
    (h := 1) le_rfl 1 hbot htop
  have hr := growthLimit hP.toIsProfile (D.actualPeriod ha) (h := 1) le_rfl 1 hbot htop
  simp only [Nat.cast_one, one_mul] at hl hr
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact ⟨hg.trans hl, hg.trans hr⟩

end Erdos361.Row24
