module

public import Erdos361.Exact.TwoBandLeftQuarter
import Erdos361.Exact.TwoBandLeftArithmetic
import Erdos361.Exact.TwoBandLeftGap
import Erdos361.Exact.TwoBandLeftLev
import Erdos361.Exact.TwoBandLeftPeriod
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality at the left endpoint of the two bands

At 79/280 a minimum above 9/140 either reaches one fifth or
forces the entire first band of order seven. For the intermediate
scales, take the prefix ending one or two minima below the cutoff.
Its Lev intervals exclude all but the full-band case.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Apply the period cap to the top of the prefix, adding a copy of
the minimum when two copies were removed from the cutoff. -/
private theorem two_band_left_top {i : ℕ} {v : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (79 / 280) = 1 / 20) (ha : 23 / 280 ≤ a) (hu : a ≤ 9 / 70)
    (hi : i = 1 ∨ i = 2) (hv : v ≤ 79 / 280 - ((i : ℝ) + 1) * a)
    (hy : IsActualPeriod U S y (a + v)) :
    (i : ℝ) * a + v ≤ 4 * (79 / 280 - a - 1 / 20) / 3 := by
  rcases le_or_gt ((i : ℝ) * a + v) (9 / 70) with hl | hl
  · linarith
  rcases lt_or_ge ((i : ℝ) * a + v) (1 / 5) with ht | ht
  · obtain ⟨z, hz⟩ : ∃ z, IsActualPeriod U S z ((i : ℝ) * a + v) := by
      rcases hi with rfl | rfl
      · exact ⟨y, by simpa using hy⟩
      · have hx : ∀ᶠ n in U, leastPositive (S n) ∈ S n :=
          Eventually.of_forall fun n => Row1.leastPositive_mem (S n)
        rw [show (↑(2 : ℕ) : ℝ) * a + v = a + (a + v) by norm_num; linarith]
        exact ⟨_, Row1.isActualPeriod_add hx hy.mem hP.scale hy.tendsto (by linarith [hy.pos])⟩
    exact (two_band_period hP hS hm (by linarith) hz hl.le ht).2
  · linarith

set_option maxHeartbeats 600000 in
/-- A short prefix either gives an excluded period, admits a
second prefix reaching the target, or fills the first band. -/
private theorem two_band_left_donor {i : ℕ} {p : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (79 / 280) = 1 / 20)
    (hi : i = 2 ∧ 9 / 140 < a ∧ a < 22 / 245 ∧ p = 1 / 20 - a / 2 ∨
      i = 1 ∧ 1 / 10 ≤ a ∧ a ≤ 9 / 70 ∧ p = 1 / 56)
    (hp : p ≤ P (79 / 280 - (i : ℝ) * a)) :
    a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56 := by
  have ⟨ha, hu, hpos, hc, hw⟩ : 9 / 140 < a ∧ a ≤ 9 / 70 ∧ 0 < p ∧
      0 ≤ 79 / 280 - (i : ℝ) * a ∧ 79 / 280 - (i : ℝ) * a - a ≤ 5 * p := by
    rcases hi with ⟨rfl, hl, ht, rfl⟩ | ⟨rfl, hl, ht, rfl⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  obtain ⟨d, k, v, hd, hk, hdk, hlo, hspan, he, ⟨y, hy⟩, hmiss, hfill⟩ :=
    two_band_left_lev hP hS (by linarith) hc hpos hp hw
  have hhi : v ≤ 79 / 280 - ((i : ℝ) + 1) * a := by linarith
  have hgate := fun h => two_band_left_top hP hS hm h hu
    (show i = 1 ∨ i = 2 from hi.elim (fun e => Or.inr e.1) (fun e => Or.inl e.1)) hhi hy
  rcases two_band_donor_check hi hd hk hdk hlo hhi hgate hmiss with
    ⟨hk₁, ha', h₁, h₂⟩ | ⟨hl, ht, hwidth, h₁, h₂⟩ | ⟨rfl, rfl, rfl⟩
  · have hmax : max (9 / 70 : ℝ) (max (4 * (79 / 280 - a - 1 / 20) / 3)
        (2 * a + 2 * v - 2 * d * p)) < 1 / 5 :=
      max_lt (by norm_num) (max_lt (by linarith) h₁)
    obtain ⟨t, hlt, ht⟩ := exists_between hmax
    rw [max_lt_iff, max_lt_iff] at hlt
    obtain ⟨z, hz⟩ := hfill hk₁ t (by linarith [hlt.1]) hlt.2.2 (ht.trans_le h₂)
    exact (hlt.2.1.not_ge (two_band_period hP hS hm ha hz hlt.1.le ht).2).elim
  · have hq := (two_band_period hP hS hm ha hy hl ht).1
    exact (two_band_left_short (h := 8) (c := 79 / 280 - (a + v)) hP
      (by linarith) (by linarith) (by linarith) hy.mem hy.tendsto (by linarith)
      (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
  · rw [show (1 : ℝ) / 8 + 1 / 56 = 1 / 7 by norm_num] at he
    have hz := profileZeroBelowScale U S P _ hP.toIsProfile hP.scale _ le_rfl
    have hs := profile_sub_le hP.toIsProfile (by norm_num : (1 : ℝ) / 8 ≤ 1 / 7)
    exact ⟨rfl, by linarith⟩

/-- Equality at 79/280 above the four-window range leaves the
order-four minimum or the full first band of order seven. -/
theorem two_band_left_profile (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 9 / 140 < a) (hm : P (79 / 280) = 1 / 20) :
    1 / 5 ≤ a ∨ a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56 := by
  rcases le_or_gt (1 / 5) a with h | h
  · exact Or.inl h
  right
  have hx : ∀ᶠ n in U, leastPositive (S n) ∈ S n :=
    Eventually.of_forall fun n => Row1.leastPositive_mem (S n)
  rcases lt_or_ge a (22 / 245) with hs | hs
  · have hy := Row1.isActualPeriod_two_mul hx hP.scale (by linarith)
    have hp := (two_band_period hP hS hm ha hy (by linarith) (by linarith)).1
    exact two_band_left_donor (i := 2) (p := 1 / 20 - a / 2) hP hS hm
      (Or.inl ⟨rfl, ha, hs, rfl⟩) (by norm_num; linarith)
  rcases lt_or_ge a (1 / 10) with hg | hg
  · exact (two_band_left_gap hP hS hm hs hg).elim
  rcases le_or_gt a (9 / 70) with hq | hq
  · exact two_band_left_donor (i := 1) (p := 1 / 56) hP hS hm
      (Or.inr ⟨rfl, hg, hq, rfl⟩) (by simpa using two_band_quarter hP hS hm hg hq)
  have hy : IsActualPeriod U S (fun n => leastPositive (S n)) a := ⟨hx, hP.scale, by linarith⟩
  obtain ⟨hp, htop⟩ := two_band_period hP hS hm ha hy hq.le h
  exact (two_band_left_short (h := 7) (c := 79 / 280 - a) (t := 0) (y := fun _ => 0)
    hP (by linarith) (by linarith) (by linarith) (Eventually.of_forall fun n => (S n).zero_mem)
    (by simp) (by norm_num) (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim

end Erdos361.Reciprocal
