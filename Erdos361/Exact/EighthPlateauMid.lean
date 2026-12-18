module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.Exact.EighthPlateauMidArithmetic
import Erdos361.Exact.EighthPlateauMidDonor
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Medium minima on the plateau starting at three eighths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Three reversed windows cover the prefix up to the smaller of
the cutoff and the last top where the windows can be paired. -/
private theorem eighth_plateau_mid_ninth (D : EighthPlateauData U S P a s)
    (hl : 1 / 10 ≤ a) (hc : WindowPairCap P a) : 1 / 9 ≤ a := by
  by_contra! hu
  let t := min s ((1 + 5 * a) / 4)
  have hs := D.hu
  have hts : t ≤ s := min_le_left _ _
  have ht : t ≤ (1 + 5 * a) / 4 := min_le_right _ _
  have hw := reverseWindows D.hP.toIsProfile D.ha.le hc t 3
    (by linarith) (by push_cast; linarith)
  rw [sum_windowMass_range] at hw
  push_cast at hw
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (t - 3 * a) (by linarith)] at hw
  have h := profile_sub_le D.hP.toIsProfile hts
  have he : t = s ∨ t = (1 + 5 * a) / 4 := min_choice _ _
  rcases he with he | he <;> linarith [D.hm]

/-- The gap just above the cutoff cannot contain an open part of
a filled residue class. -/
private theorem eighth_plateau_mid_gap (D : EighthPlateauData U S P a s)
    {L R : ℝ} {d : ℕ} {c : ZMod d} (hd : 0 < d)
    (hfill : ∀ l r : ℝ, L < l → r < R → ∀ᶠ n : ℕ in U, ∀ z : ℕ,
      (z : ZMod d) = c → l * n ≤ z → (z : ℝ) ≤ r * n → z ∈ S n) :
    s < L ∨ R ≤ s := by
  by_contra! h
  obtain ⟨hL, hR⟩ := h
  obtain ⟨B, hsB, hB⟩ := D.hgap
  obtain ⟨r, hsr, hr⟩ := exists_between (lt_min hsB hR)
  obtain ⟨v, hsv, hvr⟩ := exists_between hsr
  obtain ⟨u, hsu, huv⟩ := exists_between hsv
  obtain ⟨l, hsl, hlu⟩ := exists_between hsu
  have hlim (x : ℝ) : Tendsto (fun n : ℕ => x * n / n) U (𝓝 x) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [D.hP.le_atTop (eventually_gt_atTop 0)] with n hn
    exact (mul_div_cancel_right₀ x (Nat.cast_pos.mpr hn).ne').symm
  have hmass := A5.profile_add_le_of_fill D.hP.toIsProfile hd (by linarith [D.hl]) huv.le
    (hlim l) (hlim r) hlu hvr (hfill l r (hL.trans_lt hsl) (lt_min_iff.mp hr).2)
  have hpos := div_pos (sub_pos.mpr huv) (Nat.cast_pos.mpr hd : (0 : ℝ) < d)
  linarith [D.hm, profile_monotone D.hP.toIsProfile hsu.le,
    profile_monotone D.hP.toIsProfile (hvr.trans (lt_min_iff.mp hr).1).le]

/-- For parameter one the triple and eightfold intervals leave
only the full prefix from one ninth to one eighth. -/
private theorem eighth_plateau_mid_one {b p u v : ℝ} {d : ℕ}
    (hl : 1 / 9 ≤ a) (hu : a ≤ 1 / 8) (hs : 3 / 8 ≤ s) (hs' : s < 23 / 60)
    (hd : 1 ≤ d) (hd' : d ≤ 3) (hb : b ≤ s - 2 * a)
    (hw : d * p ≤ b - a) (hw' : b - a ≤ d * 2 * p)
    (hm : u + v + p = 1 / 12) (hpair : v ≤ a / 4) (htriple : 2 * u + v ≤ a)
    (h₃ : s < 3 * a + 2 * (b - a) - 2 * d * p ∨ 3 * a + (b - a) + 2 * d * p ≤ s)
    (h₈ : d ∣ 2 → 1 ≤ 8 * a + 2 * (b - a) - 2 * d * p ∨
      8 * a + 6 * (b - a) + 2 * d * p ≤ 1) :
    a = 1 / 9 ∧ b = 1 / 8 ∧ p = 1 / 72 := by
  interval_cases d
  · specialize h₈ (by decide)
    norm_num at h₃ h₈ hw hw'
    rcases h₃ with h₃ | h₃ <;> rcases h₈ with h₈ | h₈ <;>
      first | exfalso; linarith | exact ⟨by linarith, by linarith, by linarith⟩
  · specialize h₈ (by decide)
    norm_num at h₃ h₈ hw hw'
    rcases h₃ with h₃ | h₃ <;> rcases h₈ with h₈ | h₈ <;> exfalso <;> linarith
  · norm_num at h₃ hw hw'
    rcases h₃ with h₃ | h₃ <;> exfalso <;> linarith

/-- Among the five possible donor types, only the dense step-one
prefix can attain the plateau mass. -/
theorem eighth_plateau_mid (D : EighthPlateauData U S P a s)
    (hl : 1 / 10 ≤ a) (hu : a ≤ 1 / 8) (hc : LongThirdCap U S P)
    (ht : 2 * windowMass P a s + windowMass P a (s - a) ≤ a) :
    P (1 / 8) - P (1 / 9) = 1 / 72 := by
  have hs := D.hl
  have hs' := D.hu
  have hcap := hc (leastPositive_actualPeriod D.hP D.ha)
  have ha := eighth_plateau_mid_ninth D hl hcap
  have hm : windowMass P a s + windowMass P a (s - a) + P (s - 2 * a) = 1 / 12 := by
    unfold windowMass
    rw [show s - a - a = s - 2 * a by linarith]
    linarith [D.hm]
  have hpair : windowMass P a (s - a) ≤ a / 4 := by
    have h := hcap (s - a) (s - a) (by linarith) (by linarith) (by linarith)
    linarith
  have hp : 0 < P (s - 2 * a) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, _, hb, he, hw, hw', hy, hspan, hev, hfill⟩ :=
    T3.prefixLevBlock_mem D.hP (by linarith) hp
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have hprod : (4 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd' := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj' := (Nat.le_mul_of_pos_left j hd).trans hdj
  have h₈ (hd₂ : d ∣ 2) :
      1 ≤ 8 * a + 2 * j * (b - a) - j * (j + 1) * d * P (s - 2 * a) ∨
      8 * a + (8 - 2 * j) * (b - a) + j * (j + 1) * d * P (s - 2 * a) ≤ 1 := by
    by_contra! h
    have hh := hfill 8 (by omega) 1 1 (by simpa using h.1) (by simpa using h.2)
    obtain ⟨n, hmem, hn, hmiss⟩ := (hh.and (D.hS.and D.hP.omits)).exists
    have hr : (n : ZMod d) = (8 : ℕ) * ρ := by
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd₂.trans ((by decide : 2 ∣ 420).trans hn.1)),
        (ZMod.natCast_eq_zero_iff 8 d).mpr (hd₂.trans (by decide)), zero_mul]
    exact hmiss (hmem n hr (by simp) (by simp))
  by_cases hj₁ : j = 1
  · subst j
    have h₃ := eighth_plateau_mid_gap D hd (hfill 3 (by decide))
    norm_num at h₃ h₈ hw hw'
    obtain ⟨rfl, rfl, hp'⟩ := eighth_plateau_mid_one ha hu hs hs' hd hd' hb hw
      (by linarith only [hw']) hm hpair ht h₃ h₈
    have hz := profileZeroBelowScale U S P _ D.hP.toIsProfile D.hP.scale _ le_rfl
    linarith
  have hj₂ : j = 2 ∨ j = 3 := by omega
  have hd₁ : d = 1 := by
    rcases hj₂ with rfl | rfl <;> omega
  subst d
  specialize h₈ (by decide)
  simp only [Nat.cast_one, one_mul, mul_one] at hw hw' h₈
  have hbds := eighth_plateau_mid_donor D ha hu hcap hj₂ hb hp hw hw' hy hspan
    (hev.mono fun _ h => ⟨h.1, h.2.2⟩)
  exact (eighth_plateau_mid_arithmetic ha hu hs hs' hj₂ hb hw hw' hm hpair ht h₈ hbds).elim

end Erdos361.Reciprocal
