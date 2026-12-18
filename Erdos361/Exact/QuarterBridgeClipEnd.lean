module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row18.Fifth
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Erdos361.UpperBound.Rows.Row18.ClippedDonor
import Erdos361.Exact.QuarterBridgeClip
public import Erdos361.Exact.QuarterBridgeReverse

/-! # Two triples and a pair bound the mass below the shell -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row18

set_option maxHeartbeats 1000000 in
theorem quarter_bridge_clip_end {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hhi : s < 4 / 9)
    (hR : P s = s / 4) (hsa : (2 - 3 * s) / 7 ≤ a)
    (hA : (4 * s - 2 / 3) / 11 ≤ a) (ha' : a ≤ s - 1 / 3)
    (hpair0 : QuarterBridgePair P a) (hτ : (1 + 7 * a) / 4 < s)
    (hsh : s / 4 - a ≤ P s - P ((1 + 7 * a) / 4)) (hp : s / 4 - a ≤ P (s - 3 * a))
    (hbc : b ≤ s - 3 * a) (hyLim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hyev : ∀ᶠ n in U, y n ∈ S n ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = 1 ∧
        leastPositive (S n) ∈ prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ∧
        prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hL9 : 1 ≤ 9 * a + 6 * (b - a) - 12 * P (s - 3 * a)) : False := by
  have ha : 0 < a := by linarith
  -- The two triples and the half pair below `τ`.
  have hstep := hyev.mono fun n hn => hn.2
  have hT₁ := triple_le_of_stepOne hP h210 ha (t₀ := (1 + 7 * a) / 4) (t₁ := (1 + 7 * a) / 4)
    (t₂ := (1 + 7 * a) / 4 - 2 * a) (W := s - 4 * a - (1 - 9 * a) / 4) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hyLim
    (by linarith) hstep (by linarith) (by linarith)
  have hT₂ := triple_le_of_stepOne hP h210 ha (t₀ := (1 + 7 * a) / 4)
    (t₁ := (1 + 7 * a) / 4 - a) (t₂ := (1 + 7 * a) / 4 - a) (W := s - 4 * a - (1 - 9 * a) / 4)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hyLim (by linarith) hstep (by linarith) (by linarith)
  have hpair := hpair0 ((1 + 7 * a) / 4 - a) ((1 + 7 * a) / 4 - 2 * a)
    (by linarith) (by linarith) (by linarith)
  have hτ3 : (1 + 7 * a) / 4 - 2 * a - a = a + (1 - 9 * a) / 4 := by ring
  have hτ2 : (1 + 7 * a) / 4 - a - a = (1 + 7 * a) / 4 - 2 * a := by ring
  simp only [windowMass, hτ3, hτ2] at hT₁ hT₂ hpair
  rcases ha'.eq_or_lt with he | he
  · have := profile_monotone hP.toIsProfile
      (show a + (1 - 9 * a) / 4 ≤ s - 3 * a by linarith)
    have := profile_sub_le hP.toIsProfile hτ.le
    linarith
  rcases le_or_gt a (5 * s / 2 - 1) with hδ | hδ
  case inr =>
    have hrefl := T3.shell_le_of_reflect_mem hP (hyev.mono fun n hn => hn.1) hyLim
      (s := s) (δ := s - (1 + 7 * a) / 4) (by linarith) (by linarith)
    rw [sub_sub_cancel] at hrefl
    exact (not_lt_of_ge hsh) (hrefl.trans_lt (max_lt (by linarith) (by linarith)))
  have hQ := quarter_bridge_clip hP h210 hhi hsa hδ hτ hsh hp hbc hyLim hyev hL9
  -- Widen the search interval slightly to retain positive mass at equality.
  have hband : P (a + (1 - 9 * a) / 4) < P (a + 3 * (s / 4 - a) + (1 - 9 * a) / 20 + (s / 4 - a) / 100) := by
    have := profile_sub_le hP.toIsProfile
      (show a + 3 * (s / 4 - a) + (1 - 9 * a) / 20 + (s / 4 - a) / 100 ≤ s - 3 * a by linarith)
    linarith
  obtain ⟨z, Y, hαY, hYβ, hzS, hzY⟩ :=
    T3.exists_member_of_lt hP (show 0 ≤ a + (1 - 9 * a) / 4 by linarith) (by linarith) hband
  have hrefl := T3.shell_le_of_reflect_mem hP hzS hzY (s := s) (δ := s - (1 + 7 * a) / 4)
    (by linarith) (by linarith)
  rw [sub_sub_cancel] at hrefl
  have hshell : P s - P ((1 + 7 * a) / 4) ≤ 13 * (s / 4 - a) / 10 :=
    hrefl.trans (max_le (by linarith) (by linarith))
  linarith

end Erdos361.Reciprocal
