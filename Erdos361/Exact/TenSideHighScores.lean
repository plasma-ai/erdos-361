module

public import Erdos361.Exact.TenSideHighData
import Erdos361.Exact.TenSideHighScoresSix
import Erdos361.UpperBound.Anchors.A1.ShortPrefix
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.Anchors.A1.TwoMixed
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The three shorter prefixes at the end of the order-ten plateau

For two windows, a fixed quotient from the mixed projection cannot
carry the prescribed mass. Pairing twice at the quarter cutoff bounds
the middle window, and the two label counts bound the parts on either
side. For three windows the pair cap gives the score directly. For four,
combine the strip and sixfold bounds.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The upper part of the prefix lies in the labels of the first
slot. Take an interior endpoint before passing to the limiting cutoff. -/
private theorem ten_side_high_shell (hP : StandingProfile U S P a)
    {e : ℕ} (he : 0 < e) {C : Finset (ZMod e)} {T : ℕ → ℕ}
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (67 / 220)))
    (hC : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ C)
    {t : ℝ} (ht : 0 ≤ t) (htc : t < 67 / 220) :
    e * (P (67 / 220) - P t) ≤ C.card * (67 / 220 - t) := by
  have hpos : (0 : ℝ) < e := by exact_mod_cast he
  rw [mul_comm, ← le_div_iff₀ hpos]
  by_contra! h
  obtain ⟨x, hx, hxc⟩ := exists_between (max_lt htc
    (show 67 / 220 - (P (67 / 220) - P t - C.card * (67 / 220 - t) / e) < 67 / 220 by
      linarith))
  obtain ⟨htx, hlow⟩ := max_lt_iff.mp hx
  have hcut := (tendsto_floor_mul_div hP.le_atTop (ht.trans htx.le)).eventually_lt hT hxc
  have hbound := T3.mul_shell_le_of_classes hP ht htx.le (fun _ => C)
    (Eventually.of_forall fun _ => le_rfl) (by
      filter_upwards [hC, hcut, hP.le_atTop (eventually_gt_atTop 0)] with n hn htn hn₀ z hz _ hzE
      have hlt : ⌊x * n⌋₊ < T n := by
        exact_mod_cast (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn₀)).mp htn
      exact hn z hz (hzE.trans hlt.le))
  have hsmall : P x - P t ≤ C.card * (67 / 220 - t) / e := by
    rw [le_div_iff₀ hpos, mul_comm]
    exact hbound.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hxc.le _) (Nat.cast_nonneg _))
  linarith only [hlow, hsmall, profile_sub_le hP.toIsProfile hxc.le]

/-- For the mixed quotient of order `e`, the two label counts `j,k`
satisfy `6j + 13k < 6e`. The two lengths outside the paired window
have ratio at most `13/6`, so the prefix cannot reach equality. -/
private theorem ten_side_high_mixed (D : TenSideHighData U S P a)
    (ha : 6 / 55 ≤ a) (hu : a < 153 / 1100) :
    3 * windowMass P a (67 / 220) + windowMass P a (67 / 220 - a) ≤ a := by
  classical
  rcases A1.mixed_projection D.hP ha (by linarith) with h |
      ⟨e, b, C, B, T₀, T₁, he, hmiss, hBC, hB₀, hK, _, _, hb, hT₀, hT₁, hC, hB⟩
  · exact h
  have : NeZero e := ⟨he.ne'⟩
  have hC₀ := hBC hB₀
  have he₈ : 8 ≤ e := by
    by_contra! h
    have hd : e ∣ 4620 := by interval_cases e <;> decide
    obtain ⟨n, hbn, hn⟩ := (hb.and D.hS).exists
    apply hmiss
    rw [← hbn, (ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn.1)]
    simpa using Finset.add_mem_add (Finset.add_mem_add hC₀ hC₀) (Finset.add_mem_add hC₀ hB₀)
  have hcard : 6 * (C.card : ℝ) + 13 * B.card < 6 * e := by
    have hle := Finset.card_le_card hBC
    exact_mod_cast (show 6 * C.card + 13 * B.card < 6 * e by omega)
  set t := (1 + a) / 4 with ht
  have htc : t < 67 / 220 := by linarith
  have hupper := ten_side_high_shell D.hP he hT₀ hC (by linarith) htc
  have hlower := A1.prefix_le_window D.hP hT₁ hB (by linarith)
    (by linarith : a ≤ t - a) (by linarith)
  have hpair := D.hpair t t (by linarith) (by linarith) (by linarith)
  unfold windowMass at hpair
  have he' : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hmid := mul_le_mul_of_nonneg_right hpair he'
  have hratio := mul_le_mul_of_nonneg_left
    (show 6 * (t - a - a) ≤ 13 * (67 / 220 - t) by linarith) (Nat.cast_nonneg (α := ℝ) B.card)
  have hstrict := mul_lt_mul_of_pos_right hcard (sub_pos.mpr htc)
  rw [D.hm] at hupper
  rw [ht] at hupper hlower hmid hratio hstrict
  linarith only [hupper, hlower, hmid, hratio, hstrict]

private theorem ten_side_high_short (D : TenSideHighData U S P a) (hu : a ≤ 4 / 55) :
    a / 12 ≤ P (43 / 220 - 3 * a / 2) := by
  have ha := D.ha
  have hsix := ten_side_high_six D hu
  have hpair := D.hpair (67 / 220) ((1 + a) / 2 - 67 / 220)
    (by norm_num) (by linarith) (by linarith)
  have hstrip := A1.strip D.hP (t := 67 / 220 - a) (u := (1 + a) / 2 - 67 / 220)
    (by linarith) (by linarith)
  rw [max_eq_right (by linarith)] at hstrip
  have hmono := (windowMassBounds (U : Filter ℕ) S P _ a D.hP.toIsProfile
    (leastPositive_actualPeriod D.hP (by linarith))).1
    (show (1 + a) / 2 - 67 / 220 - a ≤ 67 / 220 - 2 * a by linarith)
  unfold windowMass at hpair hmono hsix
  rw [show (1 + a) / 2 - 67 / 220 - a - a = 43 / 220 - 3 * a / 2 by ring] at hmono
  linarith [D.hm]

/-- The short-prefix scores, including the gap between the ranges
of three windows and two windows. -/
theorem ten_side_high_scores (D : TenSideHighData U S P a) (hu : a < 153 / 1100) :
    (a ≤ 4 / 55 ∧ a / 12 ≤ P (43 / 220 - 3 * a / 2)) ∨
    (4 / 55 ≤ a ∧ a ≤ 1 / 10 ∧ 3 / 55 - a / 2 ≤ P (67 / 220 - 2 * a)) ∨
    (6 / 55 ≤ a ∧ (9 / 55 - a) / 2 ≤ P (67 / 220 - a)) := by
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a D.hP.toIsProfile D.hP.scale
  rcases le_total a (4 / 55) with ha | ha
  · exact Or.inl ⟨ha, ten_side_high_short D ha⟩
  right
  rcases lt_or_ge a (6 / 55) with hb | hb
  · have hpair := D.hpair (67 / 220) (67 / 220 - a) (by norm_num) (by linarith) (by linarith)
    unfold windowMass at hpair
    rw [show 67 / 220 - a - a = 67 / 220 - 2 * a by ring, D.hm] at hpair
    refine Or.inl ⟨ha, ?_, by linarith⟩
    rcases le_total (67 / 220 - 2 * a) a with h | h
    · linarith [hzero _ h]
    · linarith [hzero a le_rfl, profile_sub_le D.hP.toIsProfile h]
  · have h := ten_side_high_mixed D hb hu
    unfold windowMass at h
    rw [D.hm, hzero (67 / 220 - a - a) (by linarith)] at h
    exact Or.inr ⟨hb, by linarith⟩

end Erdos361.Reciprocal
