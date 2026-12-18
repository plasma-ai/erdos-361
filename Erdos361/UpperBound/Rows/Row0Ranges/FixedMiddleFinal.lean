module

public import Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorWords
import Erdos361.UpperBound.Anchors.A11.Statement
import Erdos361.UpperBound.Rows.Row0Ranges.TopCaps
import Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorG38
import Erdos361.UpperBound.Rows.Row25.HighWords
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The remaining unit donors in the upper exterior middle range -/

@[expose] public section

open Filter

namespace Erdos361.Row0Ranges

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a w : ℝ}
variable {k : ℕ} {r : ZMod 1}

private theorem three_mass_sum : P (7 / 30) = windowMass P a (7 / 30) +
    windowMass P a (7 / 30 - a) + P (7 / 30 - 2 * a) := by
  unfold windowMass
  rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring]
  ring

set_option maxHeartbeats 0 in
/-- Up to one fourteenth the two intervals adjacent to the omitted target exclude
excess for every unit donor of parameter four, five or six. -/
private theorem unit_early_le (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 1 / 16 ≤ a) (hhi : a ≤ 1 / 14) (hp : 0 < P (7 / 30 - 2 * a))
    (D : Row25.HighDonor U S P a (7 / 30 - 2 * a) w 1 k r)
    (hk : 4 ≤ k) (hk' : k ≤ 6) : P (7 / 30) ≤ 1 / 30 := by
  by_contra! hex
  have hdiv := hS.mono fun _ hn => hn.1
  have hhost := D.span_le
  have hpack := D.packing
  have hwidth := D.span_upper
  have hlast : 1 / ((1 : ℕ) : ℝ) ≤ Row25.high_levLower a w (P (7 / 30 - 2 * a)) 1 k
      (2 * k + 16 * 1) := by
    interval_cases k <;> norm_num [Row25.high_levLower] at hpack ⊢ <;> linarith
  obtain ⟨j, hj, hL, hprev⟩ := D.consecutive hP
    (hdiv.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn) (q := 1)
    (first := 2 * k) (step := 1) (last := 16) (by decide) (by decide) le_rfl
    (fun _ => Or.inl (one_dvd _)) hlast
  have htop := topCap_quarter hP hS (by linarith) (by linarith) hex
  have hsix := fixedMiddle_physical_six hP hdiv hex (by linarith) (by linarith)
  have hmix := g38_strict_mixed hP hdiv hex (by linarith) (by linarith)
    (t := 7 / 30 - 2 * a) (by linarith) (by linarith) (by linarith)
  have hpwin : windowMass P a (7 / 30 - 2 * a) = P (7 / 30 - 2 * a) := by
    rw [windowMass, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
      (7 / 30 - 2 * a - a) (by linarith), sub_zero]
  rw [hpwin] at hmix
  have hsum := three_mass_sum (P := P) (a := a)
  cases j with
  | zero =>
    rcases le_total (a / 6) ((7 / 30 + a - 1 / 8) / 16) with h | h
    all_goals
      first | rw [max_eq_right h] at hsix | rw [max_eq_left h] at hsix
      interval_cases k <;>
        norm_num [Row25.high_levLower] at hL hpack hwidth <;>
        linarith only [hL, hpack, hwidth, hhost, hlo, hhi, hp.le, htop, hsix, hmix, hsum, hex, h]
  | succ i =>
    have hi : i ≤ 15 := by omega
    have hR := hprev i rfl
    rcases le_total (a / 6) ((7 / 30 + a - 1 / 8) / 16) with h | h
    all_goals
      first | rw [max_eq_right h] at hsix | rw [max_eq_left h] at hsix
      interval_cases k <;> interval_cases i <;>
        norm_num [Row25.high_levLower, Row25.high_levUpper] at hL hR hpack hwidth <;>
        linarith only [hL, hR, hpack, hwidth, hhost, hlo, hhi, hp.le, htop, hsix, hmix, hsum, hex, h]

/-- Above one fourteenth the bottom slot occupies at most one third of the full
host. The same quotient therefore pays for three copies of its bottom mass. -/
private theorem unit_late_le (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 1 / 14 ≤ a) (hhi : a ≤ 36 / 463) (hp : 0 < P (7 / 30 - 2 * a))
    (D : Row25.HighDonor U S P a (7 / 30 - 2 * a) w 1 k r)
    (hk : 4 ≤ k) : P (7 / 30) ≤ 1 / 30 := by
  by_contra! hex
  have hdiv := hS.mono fun _ hn => hn.1
  have ha : 0 ≤ a := by linarith
  have hsix := fixedMiddle_physical_six hP hdiv hex (by linarith) (by linarith)
  rw [max_eq_left (by linarith)] at hsix
  have hsum := three_mass_sum (P := P) (a := a)
  have hpack := D.packing.trans D.span_le
  have hp₄ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (4 : ℝ) ≤ k) hp.le
  norm_num at hpack
  have hpwin : windowMass P a (7 / 30 - 2 * a) = P (7 / 30 - 2 * a) := by
    rw [windowMass, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
      (7 / 30 - 2 * a - a) (by linarith), sub_zero]
  rcases Row25.high_mixedWord_with_orderFloor hP
      (hdiv.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn) (by linarith)
      (t := 7 / 30) (u := 7 / 30 - 2 * a) (by linarith) (by linarith) (h := 4) (k := 1)
      (by decide) (by decide) (by norm_num; linarith) with
    ⟨hlow, -⟩ | ⟨e, R, b, H, h₀, h₂, hfloor⟩
  · rw [hpwin] at hlow
    norm_num at hlow
    linarith only [hlow, hsix, hp₄, hpack, hsum, hlo, hex]
  · have he := hfloor A11.fourFullWidthBound_row0 hdiv (by linarith) hex (by decide)
    have hb := H.rank_pos
    have hR := H.rank_nested
    have hn := H.full
    have hRank : 4 * R + b ≤ e + 3 := by omega
    have hRankR : (4 : ℝ) * R + b ≤ e + 3 := by exact_mod_cast hRank
    have heR : (64 : ℝ) ≤ e := by exact_mod_cast he
    have h₀' := h₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg R))
    have h₂' := h₂.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg b))
    rw [hpwin] at h₂'
    have hthird := mul_le_mul_of_nonneg_left
      (show 3 * (7 / 30 - 2 * a - a) ≤ a by linarith) (Nat.cast_nonneg b)
    have hfac : (e : ℝ) + 3 ≤ 67 * e / 64 := by linarith only [heR]
    have hpaid : (4 * windowMass P a (7 / 30) + 3 * P (7 / 30 - 2 * a)) * e ≤
        (67 * a / 64) * e := by
      nlinarith only [h₀', h₂', hthird, mul_le_mul_of_nonneg_right hRankR ha,
        mul_le_mul_of_nonneg_right hfac ha]
    have hmix := le_of_mul_le_mul_right hpaid (by linarith only [heR] : (0 : ℝ) < e)
    linarith only [hmix, hsix, hp₄, hpack, hsum, hhi, hex]

/-- All scales between one sixteenth and the five-window exterior endpoint. -/
theorem fixedMiddle_scaled : Range (1 / 16) (19 / 240) := by
  apply fixedMiddle_of_remainder
  constructor
  intro U S P a w k r hP hS hlo hhi hp _ D hk hk'
  rcases le_or_gt a (1 / 14) with ha | ha
  · exact unit_early_le hP hS hlo ha hp D hk hk'
  · exact unit_late_le hP hS ha.le hhi hp D hk

end Erdos361.Row0Ranges
