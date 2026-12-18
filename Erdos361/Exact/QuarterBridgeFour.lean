module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row18.ClippedDonor
import Erdos361.UpperBound.Rows.Row18.Fifth
import Erdos361.UpperBound.Rows.Row18.ThreeWindows
import Erdos361.UpperBound.Rows.T3.PairCap
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Erdos361.UpperBound.Rows.Row18.FourWindows
import Erdos361.Exact.QuarterBridgeClipEnd
import Erdos361.Exact.QuarterBridgeDonor
import Erdos361.Exact.QuarterBridgeParity
import Erdos361.Exact.QuarterBridgePeriod
import Erdos361.Exact.QuarterBridgeReverse
import Erdos361.Exact.FourSmallRightPair

/-! # Excluding equality with four full windows and a remainder -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row18

set_option maxHeartbeats 1000000 in
theorem quarter_bridge_four {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 13 / 30 ≤ s) (hhi : s < 4 / 9) (hsa : (2 - 3 * s) / 7 ≤ a)
    (has : a < s / 4) (ha' : a ≤ s - 1 / 3) (hR : P s = s / 4) : False := by
  have h210 := hS.mono fun _ hn => hn.1
  have ha : 0 < a := by linarith
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
  have hgap := quarter_bridge_period_gap hP h210 hlo hhi hR hsa has
  have hpair : QuarterBridgePair P a := fun _ _ hu hv hb =>
    four_small_right_pair hP hS ha (by linarith : 2 / 5 ≤ s) hhi hR.ge hu hv hb (by linarith)
  -- Both the prefix and the final shell carry at least the shortfall from the quarter.
  have h3 := quarter_bridge_donor_bound hP h210 hhi hR (by linarith) (by linarith) has
  have hp : s / 4 - a ≤ P (s - 3 * a) := by linarith
  have hτ : (1 + 7 * a) / 4 < s := by linarith
  have h4 := (quarter_bridge_reverse (K := 4) (s := (1 + 7 * a) / 4) (t := (1 + 7 * a) / 4)
    hP ha hpair (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)).1
  push_cast at h4
  have hsh : s / 4 - a ≤ P s - P ((1 + 7 * a) / 4) := by linarith
  have hev := h210.mono fun _ hn => (by decide : 2 ∣ 210).trans hn
  -- The donor's Lev block.
  have hc0 : 0 ≤ s - 3 * a := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hwLo, hwHi, hyLim, hyev, hfill⟩ :=
    T3.prefixLevBlock hP hc0 (by linarith)
  have hdj : d * j ≤ 4 := by
    by_contra! h
    have h' : (5 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ P (s - 3 * a) by linarith)]
  have hit (k : ℕ) (hk : 2 * j ≤ k) (hlat : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hL : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (s - 3 * a) < 1)
      (hU : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (s - 3 * a)) :
      False := by
    obtain ⟨n, hn, hnS, hnl⟩ := ((hfill k hk 1 1 hL hU).and (hP.omits.and hlat)).exists
    exact hnS (hn n hnl (by simp) (by simp))
  have hd4 : d ≤ 4 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj4 : j ≤ 4 := (Nat.le_mul_of_pos_left j hd).trans hdj
  have h1lat (k : ℕ) (ρ' : ZMod 1) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ' :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  interval_cases d <;> interval_cases j <;> (try omega) <;> norm_num at hwLo hwHi
  · -- Type `(1, 1)`.
    have hU9 : 9 * a + 7 * (b - a) + 2 * P (s - 3 * a) ≤ 1 := by
      by_contra! h
      exact hit 9 (by norm_num) (h1lat 9 ρ) (by push_cast; linarith) (by push_cast; linarith)
    have := profile_sub_le hP.toIsProfile (show s / 4 ≤ b by linarith)
    have := profile_sub_le hP.toIsProfile ha'
    linarith
  · -- Type `(1, 2)`: the ninefold interval contains the target.
    exact hit 9 (by norm_num) (h1lat 9 ρ) (by push_cast; linarith) (by push_cast; linarith)
  · -- Types (1, 3) and (1, 4) have the same bounds at eight and nine summands.
    have hL9 : 1 ≤ 9 * a + 6 * (b - a) - 12 * P (s - 3 * a) := by
      by_contra! h
      exact hit 9 (by norm_num) (h1lat 9 ρ) (by push_cast; linarith) (by push_cast; linarith)
    have hA : (4 * s - 2 / 3) / 11 ≤ a := by
      by_contra! h
      exact hit 8 (by norm_num) (h1lat 8 ρ) (by push_cast; linarith) (by push_cast; linarith)
    exact quarter_bridge_clip_end hP h210 hhi hR hsa hA ha' hpair hτ hsh hp hbc hyLim
      (hyev.mono fun n hn => ⟨hn.1, hn.2.2⟩) hL9
  · -- Type (1, 4).
    have hL9 : 1 ≤ 9 * a + 6 * (b - a) - 12 * P (s - 3 * a) := by
      by_contra! h
      exact hit 9 (by norm_num) (h1lat 9 ρ) (by push_cast; linarith) (by push_cast; linarith)
    have hA : (4 * s - 2 / 3) / 11 ≤ a := by
      by_contra! h
      exact hit 8 (by norm_num) (h1lat 8 ρ) (by push_cast; linarith) (by push_cast; linarith)
    exact quarter_bridge_clip_end hP h210 hhi hR hsa hA ha' hpair hτ hsh hp hbc hyLim
      (hyev.mono fun n hn => ⟨hn.1, hn.2.2⟩) hL9
  · -- Type (2, 1).
    have hcls := quarter_bridge_half hP hev (t := (1 + 7 * a) / 4) (u := s)
      (hfill 5 (by decide)) (by linarith) hτ.le (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
    linarith
  · -- Type (2, 2).
    have hcls := quarter_bridge_half hP hev (t := (1 + 7 * a) / 4) (u := s)
      (hfill 5 (by decide)) (by linarith) hτ.le (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
    linarith
  · -- Type `(3, 1)`: the ninefold interval contains the target.
    refine hit 9 (by norm_num) ?_ (by push_cast; linarith) (by push_cast; linarith)
    filter_upwards [h210] with n hn
    have h3n : (n : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff n 3).mpr ((by norm_num : 3 ∣ 210).trans hn)
    rw [h3n]
    have : (9 : ZMod 3) = 0 := by decide
    rw [show ((9 : ℕ) : ZMod 3) = 9 by norm_num, this, zero_mul]
  · -- Type (4, 1). The period gap prevents a full residue class.
    have hcls {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ s - 3 * a) :
        4 * (P v - P u) ≤ v - u := by
      suffices h : ((4 : ℕ) : ℝ) * (P v - P u) ≤ v - u by simpa using h
      apply T3.mul_shell_le_of_class hP hu huv (fun n => (leastPositive (S n) : ZMod 4))
      filter_upwards [hyev] with n hn z hz hz₁ hz₂
      have hzX : z ∈ prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ :=
        mem_prefixMembers.mpr ⟨⟨by omega, hz₂.trans
          (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n)))⟩, hz⟩
      have hdvd : 4 ∣ z - leastPositive (S n) := by
        rw [← hn.2.2.1]
        exact Finset.gcd_dvd (f := fun w => w - leastPositive (S n)) hzX
      have hle := (Finset.mem_Icc.mp (hn.2.2.2.2 hzX)).1
      rw [← Nat.sub_add_cancel hle, Nat.cast_add,
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_add]
    have := hcls ha.le ha' (by linarith)
    have := hcls (show 0 ≤ s / 4 by linarith) (show s / 4 ≤ s - 3 * a by linarith) le_rfl
    linarith

end Erdos361.Reciprocal
