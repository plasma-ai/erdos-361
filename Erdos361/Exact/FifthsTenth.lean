module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourSmallTail
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row13.ProfileTail
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum scale one tenth at two fifths

The repeated triple through three tenths and twice through two fifths
forces a strict pair in the two middle windows. Its filled classes
give the lower bound at eleven twenty-fourths.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Equality at two fifths forces growth at rate at least three sevenths
up to eleven twenty-fourths. -/
theorem fifths_tenth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : StandingProfile U S P (1 / 10))
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (2 / 5) = 1 / 10) : 1 / 8 ≤ P (11 / 24) := by
  have hx := leastPositive_actualPeriod hP (by norm_num)
  have hzero := Shared.profileZeroBelowScale U S P _ hP.toIsProfile hP.scale _ le_rfl
  have hmono := (Shared.windowMassBounds U S P _ _ hP.toIsProfile hx).1
    (by norm_num : (1 : ℝ) / 5 ≤ 3 / 10)
  have htriple := T3.repeatedSlotTriple (d := 30) (m := 7) (by norm_num) (by norm_num)
    (fun _ => T3.seven_le_of_not_dvd_30) U S P _ _ _ (3 / 10) (2 / 5) 1 hP
    (hS.mono fun _ hn => hn.1) hx (Or.inl rfl) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpair : 1 / 10 / 2 < windowMass P (1 / 10) (1 / 5) +
      windowMass P (1 / 10) (3 / 10) := by
    norm_num [windowMass, min_def, max_def] at hmono htriple ⊢
    linarith
  obtain ⟨e, b, C, F, hodd, hmiss, _, hcard, _, _, hF, htail⟩ :=
    row13_profile_pair_tail hP hS (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpair
  obtain ⟨k, hk⟩ := hodd
  have he := T3.seven_le_of_not_dvd_30 (by omega) hmiss (by omega)
  let : NeZero e := ⟨by omega⟩
  have hbound := four_small_tail hP (by omega : 3 * e ≤ 7 * C.card)
    (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) (by norm_num : (2 : ℝ) / 5 ≤ 11 / 24)
    hF htail
  linarith

end Erdos361.Reciprocal
