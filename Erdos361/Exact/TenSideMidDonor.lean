module

public import Erdos361.UpperBound.Rows.Row26.LeftGrowthDonor
import Erdos361.Exact.ElevenSideLevStrict
import Erdos361.UpperBound.Rows.Row26.G27ShellData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The translated prefix on the two doubling ranges -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row26 Shared Certificates Certificates.LevBranches Certificates.Row26Left

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem growthRight_checks : g27Growth.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, g27Growth.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- Right of 7/23, the growth estimate leaves a strictly smaller prefix. -/
theorem ten_side_mid_growth_right {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 59 / 1050 ≤ a) (ha₁ : a ≤ 623 / 10000) :
    7 * a / 8 + P (s - 4 * a) < Row26.bound s := by
  have h := T5b.levScoreStrict growthRight_checks.1 growthRight_checks.2
    (by norm_num [g27Growth, NQ.val_ofFrac]) rfl hP hD
    (by simpa [g27Growth, NQ.val_ofFrac] using hs₀)
    (by simpa [g27Growth, NQ.val_ofFrac] using hs₁)
    (by simpa [g27Growth, NQ.val_ofFrac] using ha₀)
    (by simpa [g27Growth, NQ.val_ofFrac] using ha₁)
    (by simp [g27Growth])
    (by norm_num [g27Growth, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]; linarith)
    (by simp [g27Growth])
  have ht : g27Growth.top s a = s - 4 * a := by
    norm_num [g27Growth, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
    ring
  rw [ht] at h
  norm_num [g27Growth, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  unfold Row26.bound
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem growthLeft_checks : leftGrowthBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15,
      (List.range' 1 (15 / d)).all (unitGrowthFamily leftGrowthBox.strictBox d) = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

private theorem ten_side_mid_seam {s a b p : ℝ} {d k : ℕ}
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) (ha₀ : 91 / 1650 ≤ a) (ha₁ : a ≤ 623 / 10000)
    (hp : 0 ≤ p) (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : b ≤ s - 4 * a)
    (hlo : a + k * d * p ≤ b) (hhi : b ≤ a + (k + 1) * d * p)
    (hlev : ∀ h : ℕ, 2 * k ≤ h → d ∣ 4620 → d ∣ h →
      1 ≤ levL d k h b a p ∨ levU d k h b a p ≤ 1)
    (hscore : bound s ≤ 7 * a / 8 + p) :
    d = 1 ∧ k = 1 ∧ levU 1 1 16 b a p ≤ 1 ∧ 1 ≤ levL 1 1 17 b a p := by
  let B := leftGrowthBox.strictBox
  have htop : B.top s a = s - 4 * a := by
    norm_num [B, Box.strictBox, leftGrowthBox, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
    ring
  have ha : 0 ≤ a := by linarith
  unfold bound at hscore
  have hbase : ∀ r ∈ B.base, r.Holds ![s, b, a, p] := by
    intro r hr
    simp only [B, Box.strictBox, leftGrowthBox, Box.base, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [row_holds, val_nat, val_neg, SQ.val_sub, SQ.val_negate, SQ.val_ofNQ,
        NQ.val_ofFrac] <;>
      first | exact ⟨by linarith, by linarith⟩ | linarith
  have hmax : (1 : ℝ) ≤ ((B.hmax : ℝ) + 1) * a := by
    norm_num [B, Box.strictBox, leftGrowthBox]
    linarith
  exact unit_bracket_of_checked_box B (fun _ => rfl) growthLeft_checks.1 growthLeft_checks.2
    ha hmax hp hd hk (htop.symm ▸ hb) hlo hhi hlev hbase

/-- Left of 7/23 only the step-one bracket between arities sixteen and seventeen remains. -/
theorem ten_side_mid_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) (ha₀ : 91 / 1650 ≤ a) (ha₁ : a ≤ 623 / 10000)
    (hscore : bound s ≤ 7 * a / 8 + P (s - 4 * a)) :
    ∃ b : ℝ, a + P (s - 4 * a) ≤ b ∧ b ≤ s - 4 * a ∧
      levU 1 1 16 b a (P (s - 4 * a)) ≤ 1 ∧ 1 ≤ levL 1 1 17 b a (P (s - 4 * a)) ∧
      LeftUnitFills U S a b (P (s - 4 * a)) := by
  have hp : 0 < P (s - 4 * a) := by unfold bound at hscore; linarith
  obtain ⟨b, d, k, ρ, hd, hk, hb, hlo, hhi, hfill⟩ :=
    growth_donor_fill hP (by linarith : 0 ≤ s - 4 * a) hp
  have hlev (h : ℕ) (hh : 2 * k ≤ h) (hdiv : d ∣ 4620) (hdh : d ∣ h) :
      1 ≤ levL d k h b a (P (s - 4 * a)) ∨ levU d k h b a (P (s - 4 * a)) ≤ 1 := by
    by_contra! hbad
    obtain ⟨n, hn, hnd, hmiss⟩ := ((hfill h hh 1 1 hbad.1 hbad.2).and (hD.and hP.omits)).exists
    have hρ : (n : ZMod d) = (h : ZMod d) * ρ := by
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdiv.trans hnd),
        (ZMod.natCast_eq_zero_iff h d).mpr hdh, zero_mul]
    exact hmiss (hn n hρ (by simp) (by simp))
  obtain ⟨rfl, rfl, hU, hL⟩ := ten_side_mid_seam hs₀ hs₁ ha₀ ha₁ hp.le hd hk hb hlo hhi
    hlev hscore
  norm_num at hlo hhi
  refine ⟨b, by linarith, hb, hU, hL, ?_⟩
  intro h hh α β hα hβ
  filter_upwards [hfill h (by omega) α β hα hβ] with n hn z hzl hzu
  exact hn z (Subsingleton.elim _ _) hzl hzu

end Erdos361.Reciprocal
