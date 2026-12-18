module

public import Erdos361.Exact.OuterStableData
import Erdos361.Reciprocal.Definitions
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Full limiting mass in a classified outer profile -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
  {a s m : ℝ} {k : ℕ}

/-- The baseline gives a lower bound at the join from either side.
To the right, charge at most the length of the added interval. -/
private theorem outer_stable_join (hP : StandingProfile U S P a) (hm : bandBase k s ≤ P s) :
    bandBaseline k ≤ P (bandJoin k) := by
  rcases le_total s (bandJoin k) with h | h
  · exact ((le_max_left _ _).trans hm).trans (profile_monotone hP.toIsProfile h)
  have he : bandJoin k = 1 / ((k : ℝ) + 1) + bandBaseline k := by
    unfold bandJoin bandBaseline
    field_simp
    ring
  have hr : s - 1 / ((k : ℝ) + 1) ≤ P s := (le_max_right _ _).trans hm
  linarith only [he, hr, profile_sub_le hP.toIsProfile h]

/-- Every classified shape has rate at most the original limiting
density, even when the available rows vary with divisibility. -/
private theorem outer_shape_mass (D : OuterProfileData U S P a s k)
    (hr : OuterStableRates U k s m) (h : OuterProfileShape U S P s k) : P s ≤ m := by
  have hl : bandBaseline k ≤ m := (le_max_left _ _).trans hr.hm
  have hu : s - 1 / ((k : ℝ) + 1) ≤ m := (le_max_right _ _).trans hr.hm
  rcases h with ⟨-, he, -⟩ | ⟨-, -, he, -⟩ | ⟨q, hq, hq', -, hn, he, -⟩ |
      ⟨p, hp, hpl, hpu, hn, he, -⟩ | ⟨-, -, -, he, -⟩
  · exact he.trans_le hu
  · exact he.trans_le hl
  · refine he.trans_le (hr.hmul q hq hq' ?_)
    filter_upwards [hn, D.hP.le_atTop (eventually_gt_atTop 0)] with n h hn
    rw [← h]
    exact leastNondivisor_not_dvd hn
  · exact he.trans_le (hr.hprime p hp hpl hpu hn)
  · exact he.trans_le hl

/-- The retained core gives the lower bound at the cutoff. Classification
then forces equality in that bound. -/
theorem outer_stable_mass (hk : 6 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s)
    (hu : s < 1 / (k : ℝ)) (hc : OuterClassification k s)
    (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, OuterTarget k n)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (ha : 0 ≤ a)
    (hr : OuterStableRates U k s m) (hlo : m ≤ P s) :
    OuterProfileData U S P a s k ∧ OuterProfileShape U S P s k ∧ m = P s := by
  have hm := hr.hm.trans hlo
  have hs : a ≤ s := by
    by_contra! h
    have h₀ : 0 < P s :=
      (show 0 < bandBaseline k by unfold bandBaseline; positivity).trans_le
        ((le_max_left _ _).trans hm)
    exact h₀.ne' (profileZeroBelowScale U S P a hP.toIsProfile hP.scale s h.le)
  have D : OuterProfileData U S P a s k :=
    ⟨hP, hk, hd, hx, hl, hu, ha, hs, hm, outer_stable_join hP hm,
      fun q hq hq' hn => (hr.hmul q hq hq' hn).trans hlo,
      fun p hp hpl hpu hn => (hr.hprime p hp hpl hpu hn).trans hlo⟩
  have hshape := hc D
  exact ⟨D, hshape, le_antisymm hlo (outer_shape_mass D hr hshape)⟩

end Erdos361.Reciprocal
