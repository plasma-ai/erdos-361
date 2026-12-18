module

public import Erdos361.Exact.SevenRampData
import Erdos361.Exact.FourSmallTail
import Erdos361.UpperBound.Rows.Row13.ProfileTail
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# The half-pair bound on the order-seven ramp

A strict excess forces at least three sevenths of the sites in a
tail of residue classes. If the tail starts at or below the cutoff,
this growth would force equality at eleven twenty-fourths.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A reverse pair that meets both budgets carries at most half a period. -/
theorem seven_ramp_pair (D : SevenRampData U S P a s) : SevenRampCap P a s := by
  intro u v hu hv hbudget hcut
  by_contra! hpair
  obtain ⟨e, b, C, F, hodd, hmiss, _, hcard, _, _, hF, htail⟩ :=
    row13_profile_pair_tail D.hP D.hS D.ha hu hv hbudget hpair
  have he : 7 ≤ e := by
    obtain ⟨k, hk⟩ := hodd
    by_contra! hlt
    rcases show e = 1 ∨ e = 3 ∨ e = 5 by omega with rfl | rfl | rfl <;> exact hmiss (by decide)
  let : NeZero e := ⟨by omega⟩
  let z := (s + 11 / 24 - 7 * (P (11 / 24) - P s) / 3) / 2
  have hz : s < z := by dsimp [z]; linarith [D.hm, D.hend]
  have hmono := Shared.profile_monotone D.hP.toIsProfile D.hu.le
  have hzt : z ≤ 11 / 24 := by dsimp [z]; linarith [D.hu]
  have hbound := four_small_tail D.hP (by omega : 3 * e ≤ 7 * C.card)
    (by linarith [D.hl] : 0 ≤ z) (hcut.trans_lt hz) hzt hF htail
  have hzmono := Shared.profile_monotone D.hP.toIsProfile hz.le
  dsimp [z] at hbound
  linarith [D.hm, D.hend]

end Erdos361.Reciprocal
