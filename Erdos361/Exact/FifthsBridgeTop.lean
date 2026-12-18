module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A4.Short
import Erdos361.UpperBound.Anchors.A4.Terminal
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Windows
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Rows.T3.Reflect
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

public import Erdos361.Exact.FifthsBridgeStrips
import Erdos361.UpperBound.General.JoinClip

/-! # The short prefix above four twenty-fifths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared
open scoped Pointwise

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem fifths_bridge_top (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 4 / 25 ≤ a) (ha₂ : a ≤ 31 / 175) (hB : P (59 / 140) = 1 / 10)
    (hloP : P (2 / 5) < 1 / 10) :
    ∃ (y : ℕ → ℕ) (b : ℝ), b ≤ 59 / 140 - a ∧ 11 / 20 - 7 * a / 4 ≤ b ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧ ∀ᶠ n in U, y n ∈ S n := by
  classical
  have hwin := (A5.twoWindows hP h420 (by linarith) (σ := 59 / 140) (by linarith) (by linarith)
    (by linarith) (by linarith)).2
  rw [max_eq_left (by linarith), zero_div, sub_zero] at hwin
  set p := P (59 / 140 - a) with hpdef
  have hp0 : 0 < p := by linarith
  obtain ⟨y, b, d, j, ρ, -, hbt, -, hd, hj, hlo, hhi, hbLim, hyS, -, -, hblock⟩ :=
    A5.prefixLevBlock hP (t := 59 / 140 - a) (by linarith) hp0
  have hres (d : ℕ) [Subsingleton (ZMod d)] (c : ZMod d) : ∀ᶠ n : ℕ in U, (n : ZMod d) = c :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  -- The span is at most `s - 2a < 3 p₀ ≤ 3 p`.
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' hp0.le
    linarith
  have hd2 : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj2 : j ≤ 2 := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j
  · -- The fifth block forces a full prefix through one fifth.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 5 (by norm_num)
    push_cast at hlo
    have hb : b = 1 / 5 := by
      rcases one_le_or_le_one_of_block hP (hres 1 _) hA hZ hfill with h | h <;>
        push_cast at h <;> linarith
    have hp : p = 1 / 5 - a := by linarith
    obtain ⟨z, ζ, _, hζ, htop, hlim, _, hmem⟩ := exists_prefixTop hP (by norm_num)
      (show 0 < P (59 / 140) by linarith)
    have hζ' : 2 / 5 < ζ := by
      by_contra! h
      linarith [profile_monotone hP.toIsProfile h]
    obtain ⟨A₃, Z₃, hA₃, hZ₃, hfill₃⟩ := hblock 3 (by norm_num)
    have hmem' : ∀ᶠ n in U, z n ∈ S n :=
      hmem.mono fun _ hn => (mem_prefixMembers.mp hn.2.1).2
    have h3 := one_le_or_le_one_of_shifted_block hP hmem' hlim
      (Eventually.of_forall fun n => Subsingleton.elim (n : ZMod 1) _)
      (by push_cast; linarith) hA₃ hZ₃ hfill₃
    push_cast at h3
    rcases h3 with h3 | h3 <;> linarith
  · -- Type `(1,2)`: the fifth block forces `L₅ ≥ 1`, a lower bound on the top.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 5 (by norm_num)
    push_cast at hlo
    have hL : 1 ≤ 5 * a + 4 * (b - a) - 6 * p := by
      rcases one_le_or_le_one_of_block hP (hres 1 _) hA hZ hfill with h | h <;> push_cast at h
      · linarith
      · linarith
    exact ⟨y, b, by linarith, by linarith, hbLim, hyS⟩
  · -- Stay strictly inside the doubled block when taking its even sites.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 2 (by norm_num)
    push_cast at hlo hA hZ
    rcases le_or_gt a (7 / 40) with ha₃ | ha₃
    · have hfillP := A5.profile_add_le_of_fill hP.toIsProfile (by norm_num) (s := 59 / 140)
        (t := (1 + 2 * a) / 3 - 1 / 10000) (by norm_num) (by linarith) hA hZ (by linarith) (by linarith)
        hfill
      have hwin' := (A5.twoWindows hP h420 (by linarith) (σ := (1 + 2 * a) / 3 - 1 / 10000) (by linarith)
        (by linarith) (by linarith) (by linarith)).1
      rw [max_eq_right (by linarith)] at hwin'
      push_cast at hfillP
      linarith
    · have hfillP := A5.profile_add_le_of_fill hP.toIsProfile (by norm_num) (s := 59 / 140)
        (t := 4 / 5 - 2 * a - 1 / 10000) (by norm_num) (by linarith) hA hZ (by linarith) (by linarith) hfill
      have hwin' := (A5.twoWindows hP h420 (by linarith) (σ := 4 / 5 - 2 * a - 1 / 10000) (by linarith)
        (by linarith) (by linarith) (by linarith)).1
      push_cast at hfillP
      rcases le_total 0 (5 * (4 / 5 - 2 * a - 1 / 10000) - 1 - 7 * a) with h | h
      · rw [max_eq_right h] at hwin'
        linarith
      · rw [max_eq_left h] at hwin'
        linarith
  · omega

end Erdos361.Reciprocal
