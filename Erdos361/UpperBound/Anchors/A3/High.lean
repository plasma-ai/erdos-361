module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.Rows.T7.TriplePrefix
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Anchor A3 for least scales from one sixth

On multiples of 420:

- for `1/6 ≤ a ≤ 11/60`, `P(7/18) ≤ 4/45`: the top triple at `7/18` is unsaturated, so the
  donor through `7/18 - a` has density above one half and its fivefold block contains the
  target (lines 9–24);
- for `1/6 ≤ a ≤ 11/60`, `P(23/60) ≤ 1/12`: otherwise the doubled donor block through
  `23/60 - a` fills `[23/60, 7/18]` and lifts `P(7/18)` above `4/45` (lines 34–36);
- for `11/60 ≤ a ≤ 1/4`, the unsaturated triple and the donor width give
  `P(23/60) ≤ a/3 + (23/60 - 2a)₊ ≤ 1/12` (lines 38–40);
- for `a > 1/4`, the threefold block of the whole prefix contains the target (line 42). -/

@[expose] public section

open Filter Topology

namespace Erdos361.A3

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The seven-eighteenths anchor.** On multiples of 420 with `1/6 ≤ a ≤ 11/60`,
`P(7/18) ≤ 4/45`. -/
theorem sevenEighteenths_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₀ : 1 / 6 ≤ a) (ha₁ : a ≤ 11 / 60) : P (7 / 18) ≤ 4 / 45 := by
  by_contra! hgt
  have ha : 0 < a := by linarith
  -- The top triple is unsaturated, since saturation leaves at most `3 (s - a)/8 ≤ 1/12`.
  have hZ : 3 * windowMass P a (7 / 18) ≤ a := by
    by_contra! h
    have := T7.prefix_le_of_saturated hP h420 ha (by norm_num) (by linarith) h
    linarith
  rw [windowMass] at hZ
  -- So the donor through `s - a` has mass above `4/45 - a/3` and density above one half.
  obtain ⟨w, hpw, hw, hblock⟩ := T7.unitDonor_block hP (c := 7 / 18 - a) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨A, Z, hA, hZ', hfill⟩ := hblock 5 (by norm_num)
  rcases T7.one_le_or_le_one_of_unitBlock hP hA hZ' hfill with h | h <;> push_cast at h <;>
    linarith

/-- The doubled donor block lifts `P(7/18)` by its full width above `P(23/60)`. -/
theorem twentyThreeSixtieths_le_of_le (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha₀ : 1 / 6 ≤ a) (ha₁ : a ≤ 11 / 60) :
    P (23 / 60) ≤ 1 / 12 := by
  by_contra! hgt
  have ha : 0 < a := by linarith
  have hZ : 3 * windowMass P a (23 / 60) ≤ a := by
    by_contra! h
    have := T7.prefix_le_of_saturated hP h420 ha (by norm_num) (by linarith) h
    linarith
  rw [windowMass] at hZ
  obtain ⟨w, hpw, hw, hblock⟩ := T7.unitDonor_block hP (c := 23 / 60 - a) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨A, Z, hA, hZ', hfill⟩ := hblock 2 (by norm_num)
  push_cast at hA hZ'
  have hfull := profile_eq_add_of_filled hP.toIsProfile (s := 23 / 60) (σ := 7 / 18)
    (by norm_num) (by norm_num) hA hZ' (by linarith) (by linarith) hfill
  have := sevenEighteenths_le hP h420 ha₀ ha₁
  linarith

/-- **Anchor A3 from one sixth.** On multiples of 420 with `a ≥ 1/6`, `P(23/60) ≤ 1/12`. -/
theorem twentyThreeSixtieths_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₀ : 1 / 6 ≤ a) : P (23 / 60) ≤ 1 / 12 := by
  rcases le_total a (11 / 60) with ha₁ | ha₁
  · exact twentyThreeSixtieths_le_of_le hP h420 ha₀ ha₁
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  by_contra! hgt
  have ha : 0 < a := by linarith
  rcases le_total a (1 / 4) with ha₂ | ha₂
  · -- The unsaturated triple leaves `a/3` above the donor, which has width `(s - 2 a)₊`.
    have hZ : 3 * windowMass P a (23 / 60) ≤ a := by
      by_contra! h
      have := T7.prefix_le_of_saturated hP h420 ha (by norm_num) (by linarith) h
      linarith
    rw [windowMass] at hZ
    rcases le_total (23 / 60 - a) a with h | h
    · rw [hzero _ h] at hZ
      linarith
    · have hsite := profile_sub_le hP.toIsProfile h
      rw [hzero a le_rfl] at hsite
      linarith
  · -- The whole prefix is a unit donor whose threefold block contains the target.
    rcases le_total (23 / 60) a with h | h
    · rw [hzero _ h] at hgt
      linarith
    obtain ⟨w, hpw, hw, hblock⟩ := T7.unitDonor_block hP (c := 23 / 60) (by norm_num)
      (by linarith) (by linarith)
    obtain ⟨A, Z, hA, hZ', hfill⟩ := hblock 3 (by norm_num)
    rcases T7.one_le_or_le_one_of_unitBlock hP hA hZ' hfill with h' | h' <;> push_cast at h' <;>
      linarith

end Erdos361.A3
