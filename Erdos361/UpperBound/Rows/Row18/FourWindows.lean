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

/-! # Row 18 on `[5/12, 4/9]` at minima from `(2 - 3s)/7` to the quarter

On multiples of 210 with `s ∈ [5/12, 4/9]` and a least positive member of scale
`(2 - 3s)/7 ≤ a ≤ B = s/4`, suppose `P(s) > B`. Write `r = B - a`, `δ = 1 - 9B ≥ 0` and
`τ = (1 + 7a)/4`, so that `1 = 9a + 9r + δ`.

- The three windows through `s`, `s - a`, `s - 2a` carry at most `a` (`threeWindows_le`), so the
  donor through `s - 3a` has mass `p > r` in width `w ≤ 4r`, and its step and Lev parameter
  have `d j ≤ 3`.
- Four reversed windows through `min(s, τ)` cost `a`, so the shell `(τ, s]` carries more than
  `r`; this already closes `a ≥ s - 1/3`, where `δ ≥ 3r`. Below, `δ < 3r`.
- Types `(1, 2)` and `(3, 1)`: the ninefold Lev interval contains the target.
- Type `(2, 1)`: the fivefold interval contains every complement of the shell of one parity,
  so the shell carries at most `(7r - δ)/8 < r`.
- Type `(1, 1)`: the ninefold interval forces `7w + 2p ≤ 9r + δ`, so the donor puts mass on
  `[α, B]`, `α = (4s - 1)/7`. A member of scale `Y` there is a period whose four windows through
  `s` cost `Y ≤ B` by the half pair.
- Type `(1, 3)`: the ninefold interval forces `6w - 12p ≥ 9r + δ`. If `δ ≥ r`, reflection in
  `n - y_n` at the donor maximum bounds the shell by `r`; if `a ≤ (4s - 2/3)/11`, the eightfold
  interval contains the target. Otherwise the clipped donor excludes it
  (`clippedDonor_false`). -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- **Row 18 at minima from `(2 - 3s)/7` to the quarter.** On multiples of 210 with
`s ∈ [5/12, 4/9]`, a standing profile of scale `(2 - 3s)/7 ≤ a ≤ s/4` has `P(s) ≤ s/4`. -/
theorem profile_le_fourWindows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 5 / 12 ≤ s)
    (hhi : s ≤ 4 / 9) (hsa : (2 - 3 * s) / 7 ≤ a) (has : a ≤ s / 4) : P s ≤ s / 4 := by
  by_contra! hR
  have ha : 0 < a := by linarith
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z hz
  have hwidth {z w : ℝ} (h : z ≤ w) := profile_sub_le hP.toIsProfile h
  -- The three windows near the quarter leave the donor through `s - 3a` above `r`.
  have h3 := threeWindows_le hP h210 hlo hhi hR (by linarith) (by linarith) has
  have hp : s / 4 - a < P (s - 3 * a) := by linarith
  -- Four reversed windows through `min(s, τ)`.
  rcases le_or_gt s ((1 + 7 * a) / 4) with hτ | hτ
  · have := reversed_le hP h210 (by linarith) hhi hR ha (K := 4) (τ := s) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this
    linarith
  have h4 := reversed_le hP h210 (by linarith) hhi hR ha (K := 4) (τ := (1 + 7 * a) / 4)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith)
  push_cast at h4
  -- The shell `(τ, s]` carries more than `r`; at `a ≥ s - 1/3` it is narrower than `r`.
  have hsh : s / 4 - a < P s - P ((1 + 7 * a) / 4) := by linarith
  rcases le_or_gt (s - 1 / 3) a with h13 | h13
  · have := hwidth hτ.le
    linarith
  -- The donor's Lev block.
  have hc0 : 0 ≤ s - 3 * a := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hwLo, hwHi, hyLim, hyev, hfill⟩ :=
    T3.prefixLevBlock hP hc0 (by linarith)
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ P (s - 3 * a) by linarith)]
  have hit (k : ℕ) (hk : 2 * j ≤ k) (hlat : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hL : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (s - 3 * a) < 1)
      (hU : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (s - 3 * a)) :
      False := by
    obtain ⟨n, hn, hnS, hnl⟩ := ((hfill k hk 1 1 hL hU).and (hP.omits.and hlat)).exists
    exact hnS (hn n hnl (by simp) (by simp))
  have hd3 : d ≤ 3 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj3 : j ≤ 3 := (Nat.le_mul_of_pos_left j hd).trans hdj
  have h1lat (k : ℕ) (ρ' : ZMod 1) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ' :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  interval_cases d <;> interval_cases j <;> (try omega) <;> norm_num at hwLo hwHi
  · -- Type `(1, 1)`: the donor puts mass on `[α, B]`, where a period costs at most `B`.
    have hU9 : 9 * a + 7 * (b - a) + 2 * P (s - 3 * a) ≤ 1 := by
      by_contra! h
      exact hit 9 (by norm_num) (h1lat 9 ρ) (by push_cast; linarith) (by push_cast; linarith)
    have hα0 : 0 ≤ (4 * s - 1) / 7 := by linarith
    have hband : P ((4 * s - 1) / 7) < P (s / 4) := by
      have h₁ := hwidth (show s / 4 ≤ b by linarith)
      rcases le_total ((4 * s - 1) / 7) a with h | h
      · rw [hzero _ h]
        linarith
      · have h₂ := hwidth h
        rw [hzero a le_rfl] at h₂
        linarith
    obtain ⟨z, Y, hαY, hYB, hzS, hzY⟩ := T3.exists_member_of_lt hP hα0 (by linarith) hband
    have hx : IsActualPeriod U S z Y := ⟨hzS, hzY, by linarith⟩
    have hp₁ := T3.quarterPairCap_upper hP h210 (by linarith) hhi hR hx (u := s - 3 * Y)
      (v := s) (by linarith) (by linarith) (by linarith) (by linarith)
    have hp₂ := T3.quarterPairCap_upper hP h210 (by linarith) hhi hR hx (u := s - 2 * Y)
      (v := s - Y) (by linarith) (by linarith) (by linarith) (by linarith)
    have hz₀ := hzero (s - 3 * Y - Y) (by linarith)
    simp only [windowMass, show s - 2 * Y - Y = s - 3 * Y by ring,
      show s - Y - Y = s - 2 * Y by ring] at hp₁ hp₂
    linarith
  · -- Type `(1, 2)`: the ninefold interval contains the target.
    exact hit 9 (by norm_num) (h1lat 9 ρ) (by push_cast; linarith) (by push_cast; linarith)
  · -- Type `(1, 3)`.
    have hL9 : 1 ≤ 9 * a + 6 * (b - a) - 12 * P (s - 3 * a) := by
      by_contra! h
      exact hit 9 (by norm_num) (h1lat 9 ρ) (by push_cast; linarith) (by push_cast; linarith)
    rcases le_or_gt a ((4 * s - 2 / 3) / 11) with hA | hA
    · -- The eightfold interval contains the target.
      exact hit 8 (by norm_num) (h1lat 8 ρ) (by push_cast; linarith) (by push_cast; linarith)
    rcases le_or_gt (5 * s / 2 - 1) a with hδ | hδ
    · -- Reflection in `n - y_n` at the donor maximum bounds the shell by `r`.
      have hrefl := T3.shell_le_of_reflect_mem hP (hyev.mono fun n hn => hn.1) hyLim
        (s := s) (δ := s - (1 + 7 * a) / 4) (by linarith) (by linarith)
      rw [sub_sub_cancel] at hrefl
      have : max (s - (1 - b) / 2) ((1 - b) / 2 - s + (s - (1 + 7 * a) / 4)) ≤ s / 4 - a :=
        max_le (by linarith) (by linarith)
      linarith
    · -- The clipped donor.
      exact clippedDonor_false hP h210 hhi hR hsa hA hδ hτ hsh hp hbc hyLim
        (hyev.mono fun n hn => ⟨hn.1, hn.2.2⟩) hL9
  · -- Type `(2, 1)`: the shell has one parity.
    have hfill5 := hfill 5 (by norm_num) (1 - s) (1 - (1 + 7 * a) / 4) (by push_cast; linarith)
      (by push_cast; linarith)
    have hpar : ∀ x c : ZMod 2, x ≠ c + 1 → x = c := by decide
    have hcls := T3.mul_shell_le_of_class (m := 2) hP (by linarith) hτ.le
      (fun n => (n : ZMod 2) - 5 * ρ + 1) (by
        filter_upwards [hfill5, hP.omits, hP.le_atTop (eventually_gt_atTop 0)] with n hn hnS hn0
        intro z hz hz₁ hz₂
        by_contra hzc
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hzs : (z : ℝ) ≤ s * n :=
          (Nat.cast_le.mpr hz₂).trans (Nat.floor_le (by positivity))
        have hzτ : (1 + 7 * a) / 4 * n < z :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hz₁)
        have hzn : z ≤ n := by
          have : (z : ℝ) ≤ n := by nlinarith
          exact_mod_cast this
        have hmem := hn (n - z) (by
          rw [Nat.cast_sub hzn, hpar _ _ hzc]
          ring) (by rw [Nat.cast_sub hzn]; nlinarith) (by rw [Nat.cast_sub hzn]; nlinarith)
        apply hnS
        have := (S n).add_mem hmem hz
        rwa [Nat.sub_add_cancel hzn] at this)
    push_cast at hcls
    linarith
  · -- Type `(3, 1)`: the ninefold interval contains the target.
    refine hit 9 (by norm_num) ?_ (by push_cast; linarith) (by push_cast; linarith)
    filter_upwards [h210] with n hn
    have h3n : (n : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff n 3).mpr ((by norm_num : 3 ∣ 210).trans hn)
    rw [h3n]
    have : (9 : ZMod 3) = 0 := by decide
    rw [show ((9 : ℕ) : ZMod 3) = 9 by norm_num, this, zero_mul]

end Erdos361.Row18
