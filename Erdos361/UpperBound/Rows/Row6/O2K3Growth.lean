module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Anchors.A1.TwoGrowth
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Direct and reflected growth for a parameter-three O2 donor -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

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

/-- Apply Lev growth after subtracting the least donor member and dividing by its difference
step. Dilation and translation embed the repeated sums back into the original donor sums. -/
private theorem levMass_le_normalized_card {X : Finset ℕ} {lo hi d : ℕ} (hlo : lo ∈ X) (hhi : hi ∈ X)
    (hX : X ⊆ Finset.Icc lo hi) (hstep : differenceStep X lo = d) (hcard : 3 ≤ X.card)
    {h : ℕ} (hh : 1 ≤ h) :
    levMass h X.card ((hi - lo) / d : ℕ) - (h : ℝ) ^ 2 ≤ (h • X).card := by
  have hlt : lo < hi := by
    have h := Finset.card_le_card hX
    rw [Nat.card_Icc] at h
    omega
  obtain ⟨B, hd, -, h₀B, hLB, hB, hgcd, hBc, hXB⟩ := exists_normalizedBlock hlo hhi hX hlt
  rw [hstep] at hd hLB hB hXB
  have hBstep : differenceStep B 0 = 1 := by
    change B.gcd (fun t => t - 0) = 1
    have hfun : (fun t : ℕ => t - 0) = id := funext fun t => by simp only [Nat.sub_zero, id_eq]
    rw [hfun]
    exact hgcd
  have hg := levMass_le_card h₀B hLB hB hBstep (by omega : 3 ≤ B.card) hh
  simp only [Nat.sub_zero, hBc] at hg
  refine hg.trans (Nat.cast_le.mpr ?_)
  refine Finset.card_le_card_of_injOn (fun t => h * lo + d * t) (fun t ht => ?_) ?_
  · rw [hXB]
    exact mul_add_mem_nsmul_image ht
  · intro t _ u _ htu
    change h * lo + d * t = h * lo + d * u at htu
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel htu)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The limiting count of the sums of a donor before padding by the minimum. -/
private theorem levMass_le_profile (hP : StandingProfile U S P a) (D : O2Donor U S P a)
    (hp : 0 < P (37 / 84 - 3 * a)) {h : ℕ} (hh : 1 ≤ h) :
    levMass h (P (37 / 84 - 3 * a)) ((D.b - a) / D.d) ≤ P (h * D.b) - P (h * a) := by
  classical
  let X n := prefixMembers (S n) ⌊(37 / 84 - 3 * a) * n⌋₊
  let lo n := leastPositive (S n)
  have hm : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P (37 / 84 - 3 * a))) := by
    simpa [X, card_prefixMembers, prefixDensity] using hP.tendsto (37 / 84 - 3 * a)
  have hw : Tendsto (fun n => ((D.top n - lo n : ℕ) : ℝ) / n) U (𝓝 (D.b - a)) := by
    refine (D.top_limit.sub hP.scale).congr' ?_
    filter_upwards [D.members] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2 hn.1)).2, sub_div]
  have hd : (0 : ℝ) < D.d := by exact_mod_cast D.d_pos
  have hwidth : Tendsto (fun n => (((D.top n - lo n) / D.d : ℕ) : ℝ) / n) U
      (𝓝 ((D.b - a) / D.d)) := by
    refine (hw.div_const (D.d : ℝ)).congr' ?_
    filter_upwards [D.members, D.step_const] with n hn hstep
    have hdiv : D.d ∣ D.top n - lo n := by
      rw [← hstep]
      exact Finset.gcd_dvd hn.2.1
    have hwidth : ((D.top n - lo n : ℕ) : ℝ) / D.d = (((D.top n - lo n) / D.d : ℕ) : ℝ) := by
      apply (div_eq_iff hd.ne').2
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv]
    change ((D.top n - lo n : ℕ) : ℝ) / n / D.d = _
    rw [div_right_comm, hwidth]
  have hleft : Tendsto (fun n => levMass h ((X n).card / (n : ℝ))
      ((((D.top n - lo n) / D.d : ℕ) : ℝ) / n)) U
      (𝓝 (levMass h (P (37 / 84 - 3 * a)) ((D.b - a) / D.d))) := by
    unfold levMass
    exact hm.add (tendsto_finsetSum _ fun i _ => hwidth.min (hm.const_mul ((i + 2 : ℕ) : ℝ)))
  have hL : Tendsto (fun n => ((h * lo n : ℕ) : ℝ) / n) U (𝓝 (h * a)) := by
    simpa only [lo, Nat.cast_mul, mul_div_assoc] using hP.scale.const_mul (h : ℝ)
  have hR : Tendsto (fun n => ((h * D.top n : ℕ) : ℝ) / n) U (𝓝 (h * D.b)) := by
    simpa only [Nat.cast_mul, mul_div_assoc] using D.top_limit.const_mul (h : ℝ)
  have hU := profileAlongCutoffs U S P hP.toIsProfile _ _ hR
  have hL := profileAlongCutoffs U S P hP.toIsProfile _ _ hL
  have hE := (tendsto_const_div_atTop_nhds_zero_nat ((h : ℝ) ^ 2 + 1)).mono_left hP.le_atTop
  have hlim : levMass h (P (37 / 84 - 3 * a)) ((D.b - a) / D.d) - 0 ≤ P (h * D.b) - P (h * a) := by
    refine le_of_tendsto_of_tendsto (hleft.sub hE) (hU.sub hL) ?_
    filter_upwards [D.members, D.step_const, eventually_block_large hP.le_atTop hm hp hw] with n hn hstep hcard
    have h₁ : lo n ∈ X n := hn.1
    have h₂ : D.top n ∈ X n := hn.2.1
    have hX : X n ⊆ Finset.Icc (lo n) (D.top n) := hn.2.2
    have hlotop := (Finset.mem_Icc.mp (hX h₁)).2
    let G := (Finset.Ioc (h * lo n) (h * D.top n)).filter (· ∈ S n)
    have hsub : h • X n ⊆ insert (h * lo n) G := by
      intro z hz
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_Icc.mp (Anchors.nsmul_subset_Icc hX h hz)
      rcases eq_or_lt_of_le hz₁ with he | he
      · rw [← he]
        exact Finset.mem_insert_self _ _
      · rw [← Nat.mul_add, Nat.add_sub_of_le hlotop] at hz₂
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨he, hz₂⟩,
          Anchors.mem_of_mem_nsmul (fun x hx => (mem_prefixMembers.mp hx).2) hz⟩)
    have hc : ((h • X n).card : ℝ) ≤ (G.card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hg := levMass_le_normalized_card h₁ h₂ hX hstep hcard.2.1 hh
    have hcount : semigroupPrefixCard (S n) (h * D.top n) =
        semigroupPrefixCard (S n) (h * lo n) + G.card :=
      semigroupPrefixCard_eq_add (S n) (Nat.mul_le_mul_left _ hlotop)
    have hg' : levMass h (X n).card ((D.top n - lo n) / D.d : ℕ) - ((h : ℝ) ^ 2 + 1) ≤ (G.card : ℝ) :=
      by linarith only [hg, hc]
    change levMass h ((X n).card / (n : ℝ)) ((((D.top n - lo n) / D.d : ℕ) : ℝ) / n) -
      ((h : ℝ) ^ 2 + 1) / n ≤
      ((semigroupPrefixCard (S n) (h * D.top n) : ℝ) / n) -
        ((semigroupPrefixCard (S n) (h * lo n) : ℝ) / n)
    rw [hcount, Nat.cast_add, levMass_div _ _ _ _ (Nat.cast_nonneg n), ← sub_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    linarith only [hg']
  simpa only [sub_zero] using hlim

/-- For a step-one donor at least twice as wide as its mass, the double has mass
at least three times the donor mass. -/
theorem o2_step_one_double_growth (hP : StandingProfile U S P a) (D : O2Donor U S P a)
    (hd : D.d = 1) (hp : 0 < P (37 / 84 - 3 * a)) (hw : 2 * P (37 / 84 - 3 * a) ≤ D.b - a) :
    3 * P (37 / 84 - 3 * a) ≤ P (2 * D.b) - P (2 * a) := by
  have h := levMass_le_profile hP D hp (h := 2) (by norm_num)
  norm_num [hd, levMass, Finset.sum_range_succ] at h
  rw [min_eq_right hw] at h
  linarith only [h]

/-- The twofold mass of a step-two donor whose width is at most four times its mass. -/
theorem o2_step_two_double_growth (hP : StandingProfile U S P a) (D : O2Donor U S P a)
    (hd : D.d = 2) (hp : 0 < P (37 / 84 - 3 * a)) (hw : D.b - a ≤ 4 * P (37 / 84 - 3 * a)) :
    P (37 / 84 - 3 * a) + (D.b - a) / 2 ≤ P (2 * D.b) - P (2 * a) := by
  have h := levMass_le_profile hP D hp (h := 2) (by norm_num)
  norm_num [hd, levMass, Finset.sum_range_succ] at h
  rw [min_eq_left (by linarith only [hw] : (D.b - a) / 2 ≤ 2 * P (37 / 84 - 3 * a))] at h
  exact h

/-- Padding a sum of two to six copies of the donor by copies of the minimum produces the
direct growth row at the parameter-three cost. -/
theorem o2_k3_growth (hP : StandingProfile U S P a) (D : O2Donor U S P a) (ha : 0 < a)
    (hd : D.d = 1) (hk : D.k = 3) (hp : 0 < P (37 / 84 - 3 * a)) {h m : ℕ}
    (hh₀ : 2 ≤ h) (hh₁ : h ≤ 6) (hm : h ≤ m) :
    (if h = 2 then 3 * P (37 / 84 - 3 * a) else
      6 * P (37 / 84 - 3 * a) + ((h - 3 : ℕ) : ℝ) * (D.b - a)) ≤
      P (m * a + h * (D.b - a)) - P (m * a) := by
  let p := P (37 / 84 - 3 * a)
  let w := D.b - a
  have hspan₁ : 3 * p ≤ w := by simpa [hd, hk, p, w] using D.span
  have hspan₂ : w ≤ 4 * p := by
    have h := D.span_hi
    norm_num [hd, hk] at h
    dsimp only [p, w]
    linarith only [h]
  have h₂ : min w (2 * p) = 2 * p := min_eq_right (by linarith)
  have h₃ : min w (3 * p) = 3 * p := min_eq_right hspan₁
  have h₄ : min w (4 * p) = w := min_eq_left hspan₂
  have h₅ : min w (5 * p) = w := min_eq_left (by linarith)
  have h₆ : min w (6 * p) = w := min_eq_left (by linarith)
  have hc : levMass h p w = if h = 2 then 3 * p else 6 * p + ((h - 3 : ℕ) : ℝ) * w := by
    interval_cases h <;> norm_num [levMass, Finset.sum_range_succ, h₂, h₃, h₄, h₅, h₆] <;> ring
  have hg := levMass_le_profile hP D hp (by omega : 1 ≤ h)
  simp only [hd, Nat.cast_one, div_one] at hg
  change levMass h p w ≤ _ at hg
  rw [hc] at hg
  have hshift := growthLimit hP.toIsProfile (leastPositive_actualPeriod hP ha) (h := 1) le_rfl (m - h)
    (bot := h * a) (top := h * D.b) (by positivity)
    (mul_le_mul_of_nonneg_left D.b_ge (Nat.cast_nonneg h))
  have hsum : (h : ℝ) + ((m - h : ℕ) : ℝ) = m := by exact_mod_cast Nat.add_sub_of_le hm
  simp only [Nat.cast_one, one_mul] at hshift
  rw [show (h : ℝ) * a + ((m - h : ℕ) : ℝ) * a = m * a by rw [← hsum]; ring,
      show (h : ℝ) * D.b + ((m - h : ℕ) : ℝ) * a = m * a + h * (D.b - a) by rw [← hsum]; ring] at hshift
  exact hg.trans hshift

/-- The direct growth row at parameter four, including the padded reflected intervals. -/
theorem o2_k4_growth (hP : StandingProfile U S P a) (D : O2Donor U S P a) (ha : 0 < a)
    (hd : D.d = 1) (hk : D.k = 4) (hp : 0 < P (37 / 84 - 3 * a)) {h m : ℕ}
    (hh₀ : 3 ≤ h) (hh₁ : h ≤ 6) (hm : h ≤ m) :
    (if h = 3 then 6 * P (37 / 84 - 3 * a) else
      10 * P (37 / 84 - 3 * a) + ((h - 4 : ℕ) : ℝ) * (D.b - a)) ≤
      P (m * a + h * (D.b - a)) - P (m * a) := by
  let p := P (37 / 84 - 3 * a)
  let w := D.b - a
  have hspan₁ : 4 * p ≤ w := by have h := D.span; norm_num [hd, hk] at h; exact h
  have hspan₂ : w ≤ 5 * p := by
    have h := D.span_hi
    norm_num [hd, hk] at h
    dsimp only [p, w]
    linarith only [h]
  have h₂ : min w (2 * p) = 2 * p := min_eq_right (by linarith only [hspan₁, hp])
  have h₃ : min w (3 * p) = 3 * p := min_eq_right (by linarith only [hspan₁, hp])
  have h₄ : min w (4 * p) = 4 * p := min_eq_right hspan₁
  have h₅ : min w (5 * p) = w := min_eq_left hspan₂
  have h₆ : min w (6 * p) = w := min_eq_left (by linarith only [hspan₂, hp])
  have hc : levMass h p w = if h = 3 then 6 * p else 10 * p + ((h - 4 : ℕ) : ℝ) * w := by
    interval_cases h <;> norm_num [levMass, Finset.sum_range_succ, h₂, h₃, h₄, h₅, h₆] <;> ring
  have hg := levMass_le_profile hP D hp (by omega : 1 ≤ h)
  simp only [hd, Nat.cast_one, div_one] at hg
  change levMass h p w ≤ _ at hg
  rw [hc] at hg
  have hshift := growthLimit hP.toIsProfile (leastPositive_actualPeriod hP ha) (h := 1) le_rfl (m - h)
    (bot := h * a) (top := h * D.b) (by positivity)
    (mul_le_mul_of_nonneg_left D.b_ge (Nat.cast_nonneg h))
  have hsum : (h : ℝ) + ((m - h : ℕ) : ℝ) = m := by exact_mod_cast Nat.add_sub_of_le hm
  simp only [Nat.cast_one, one_mul] at hshift
  rw [show (h : ℝ) * a + ((m - h : ℕ) : ℝ) * a = m * a by rw [← hsum]; ring,
      show (h : ℝ) * D.b + ((m - h : ℕ) : ℝ) * a = m * a + h * (D.b - a) by rw [← hsum]; ring] at hshift
  exact hg.trans hshift

end Erdos361.Row6
