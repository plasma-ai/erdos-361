module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.Windows
import Erdos361.UpperBound.General.JoinPeriods
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

public import Erdos361.Exact.FifthsBridgeStrips
import Erdos361.UpperBound.Anchors.A4.Short

/-! # Strictness between the join and the two-window endpoint -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared A4

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem fifths_bridge_even (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 37 / 280 ≤ a) (ha₂ : a ≤ 27 / 196) : P (59 / 140) < 1 / 10 := by
  by_contra! hB
  have hentry := entry_at_join hP h420 ha₁ (by linarith)
  set t : ℝ := 59 / 140 - 2 * a with ht
  have hp₀ : 0 < P t := by linarith
  obtain ⟨y, b, d, j, ρ, hab, hbt, -, hd, hj, hlo, hhi, -, -, -, -, hblock⟩ :=
    A5.prefixLevBlock hP (t := t) (by linarith) hp₀
  -- Packing: `d j p ≤ w ≤ u - 3a < 3 p₀ ≤ 3 p`.
  have hdj : d * j ≤ 2 := by
    have h3 : ((d * j : ℕ) : ℝ) < 3 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_right h hp₀.le
      push_cast at this
      linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h3)
  have hd2 : d ≤ 2 := le_trans (Nat.le_mul_of_pos_right d hj) hdj
  have hj2 : j ≤ 2 := le_trans (Nat.le_mul_of_pos_left j hd) hdj
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod 1) = 7 * 0 := Eventually.of_forall fun _ =>
    Subsingleton.elim _ _
  interval_cases d <;> interval_cases j <;> simp only [Nat.reduceMul] at hdj <;> try omega
  · -- `(1,1)`: the sevenfold block straddles the target.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
    have h7 := one_le_or_le_one_of_block hP hres hA hZ
      (hfill.mono fun n hn z _ => hn z (Subsingleton.elim _ _))
    push_cast at h7 hlo hhi
    rcases h7 with h7 | h7 <;> linarith
  · -- `(1,2)`: the same block.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
    have h7 := one_le_or_le_one_of_block hP hres hA hZ
      (hfill.mono fun n hn z _ => hn z (Subsingleton.elim _ _))
    push_cast at h7 hlo hhi
    rcases h7 with h7 | h7 <;> linarith
  · -- `(2,1)`: the even block `2 D_n` contains members at the forbidden period `89/300`.
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 2 (by norm_num)
    push_cast at hA hZ hlo hhi
    obtain ⟨z, hz, hzY⟩ := exists_member_of_evenFill (Y := 89 / 300) hP.le_atTop hA hZ
      (by norm_num) (by linarith) (by linarith)
      (hfill.mono fun n hn z hz => hn z (by rw [hz, ZMod.natCast_self, zero_mul]))
    exact not_period_of_excess hP h420 (show 89 / 900 < P (59 / 140) by linarith) hz hzY (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by norm_num)

/-- **The site estimate.** On `27/196 ≤ a ≤ 3/20`, `P(59/140) ≤ 2a/3 + (59/140 - 3a)₊ < 1/10`. -/
theorem fifths_bridge_site (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 27 / 196 < a) (ha₂ : a < 3 / 20) : P (59 / 140) < 1 / 10 := by
  have hentry := entry_at_join hP h420 (by linarith) (by linarith)
  rcases le_total (59 / 140 - 2 * a) a with h | h
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h] at hentry
    linarith
  · have hsite := profile_sub_le hP.toIsProfile h
    rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl] at hsite
    linarith

/-- **Two windows.** On `3/20 ≤ a ≤ 4/25`, `P(59/140) < 1/10`: anchor A5's two-window bound at
`σ = 59/140`, or below `59/392` at `σ = 14a/5` with the site bound. -/
theorem fifths_bridge_two (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 3 / 20 ≤ a) (ha₂ : a < 4 / 25) : P (59 / 140) < 1 / 10 := by
  rcases le_total a (59 / 392) with h | h
  · have hw := (A5.twoWindows hP h420 (by linarith) (σ := 14 * a / 5) (by linarith)
      (by linarith) (by linarith) (by linarith)).1
    rw [max_eq_right (by linarith)] at hw
    have hsite := profile_sub_le hP.toIsProfile (show 14 * a / 5 ≤ 59 / 140 by linarith)
    linarith
  · have hw := (A5.twoWindows hP h420 (by linarith) (σ := 59 / 140) (by linarith)
      (by linarith) (by linarith) (by linarith)).1
    rcases le_total 0 (5 * (59 / 140 : ℝ) - 1 - 7 * a) with h' | h'
    · rw [max_eq_right h'] at hw
      linarith
    · rw [max_eq_left h'] at hw
      linarith

end Erdos361.Reciprocal
