module

public import Erdos361.Exact.FifthsBridgeMiddle
public import Erdos361.Exact.FifthsBridgeJoin
public import Erdos361.Exact.FifthsBridgeSite
public import Erdos361.Exact.FifthsBridgeTop
public import Erdos361.Exact.FifthsBridgeWhole
import Erdos361.Exact.FifthsLarge
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two interval shapes at the switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

theorem fifths_bridge_switch {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (ha : 0 ≤ a)
    (hcase : 3 / 70 < a ∨ ∀ᶠ n in U, 11 ∣ n) (hm : P (59 / 140) = 1 / 10) :
    P (1 / 5) - P (1 / 6) = 1 / 30 ∨ P (1 / 7) - P (1 / 8) = 1 / 56 := by
  have hmin := fifths_bridge_middle hP h420 hx ha hcase hm
  rcases lt_or_ge a (37 / 280) with h | h
  · exact Or.inr (fifths_bridge_join hP h420 hm hmin h)
  rcases le_or_gt a (27 / 196) with h₁ | h₁
  · exact (hm.not_lt (fifths_bridge_even hP h420 h h₁)).elim
  rcases lt_or_ge a (3 / 20) with h₂ | h₂
  · exact (hm.not_lt (fifths_bridge_site hP h420 h₁ h₂)).elim
  rcases lt_or_ge a (4 / 25) with h₃ | h₃
  · exact (hm.not_lt (fifths_bridge_two hP h420 h₂ h₃)).elim
  left
  have h30 := (h420.and hx).mono fun _ hn => And.intro ((by decide : 30 ∣ 420).trans hn.1) hn.2
  apply fifths_large hP h30 h₂
  have hmono := profile_monotone hP.toIsProfile (show (2 : ℝ) / 5 ≤ 59 / 140 by norm_num)
  refine (hmono.trans_eq hm).eq_or_lt.resolve_right fun hlow => ?_
  have h₄ : 6 / 35 ≤ a := by
    by_contra! h
    obtain ⟨_, _, hb, hb', _, _⟩ := fifths_bridge_top hP h420 h₃ (by linarith) hm hlow
    linarith
  have h₅ : a ≤ 9 / 28 := by
    rcases le_total a (59 / 140) with h | h
    · have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
      linarith [profile_sub_le hP.toIsProfile h]
    · linarith [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h]
  exact fifths_bridge_whole hP h420 h₄ h₅ (fun h => fifths_bridge_top hP h420 h₃ h hm hlow) hm hlow

end Erdos361.Reciprocal
