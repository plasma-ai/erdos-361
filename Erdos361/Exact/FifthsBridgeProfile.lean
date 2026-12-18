module

public import Erdos361.Exact.FifthsBridgeEleven
public import Erdos361.Exact.FifthsBridgeSwitch
import all Erdos361.Exact.FinalSwitchProfile
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transfer from the three switch points to the whole open interval -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

theorem fifths_bridge_control {s : ℝ} (hl : 2 / 5 < s) (hu : s < 3 / 7) :
    FifthsBridgeControl s := by
  intro U S P a m hP hd ha he hm
  have h420 := hd.mono fun _ hn => hn.1
  have hmin := hd.mono fun _ hn => hn.2
  have hm₀ : 1 / 10 ≤ m ∧ s - 9 / 28 ≤ m := by
    obtain ⟨n, hn⟩ := he.exists
    rw [← hn, fifthsBridgeMass]
    split
    · exact ⟨le_max_left _ _, le_max_right _ _⟩
    · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  obtain ⟨hm₁, hm₂⟩ := hm₀
  by_cases hcase : 3 / 70 < a ∨ ∀ᶠ n in U, 11 ∣ n
  · have hb := fifths_bridge_plateau_bound hP h420 (hcase.imp_left le_of_lt)
    have hfix : P (59 / 140) = 1 / 10 ∧ P s = m := by
      rcases le_total s (59 / 140) with h | h
      · have := profile_monotone hP.toIsProfile h
        constructor <;> linarith
      · have := profile_sub_le hP.toIsProfile h
        constructor <;> linarith
    refine ⟨hfix.2, ?_⟩
    rcases fifths_bridge_switch hP h420 hmin ha hcase hfix.1 with hf | hf
    · exact Or.inl hf
    refine Or.inr (Or.inl ⟨?_, hf⟩)
    obtain ⟨_, _, hy⟩ := period_of_full_interval hP (s := 1 / 8) (t := 1 / 7)
      (by norm_num) (by norm_num) (by linarith)
    have hg := growthLimit hP.toIsProfile hy (by decide : 1 ≤ 3) 0
      (bot := 1 / 8) (top := 1 / 7) (by norm_num) (by norm_num)
    norm_num at hg
    linarith [profile_sub_le hP.toIsProfile (show (3 : ℝ) / 8 ≤ s by linarith),
      profile_sub_le hP.toIsProfile (show (59 : ℝ) / 140 ≤ 3 / 7 by norm_num)]
  have ha' : a ≤ 3 / 70 := le_of_not_gt fun h => hcase (Or.inl h)
  have h11 : ∀ᶠ n in U, ¬ 11 ∣ n := Ultrafilter.eventually_not.mpr fun h => hcase (Or.inr h)
  have hm₃ : (5 * s - 1) / 11 ≤ m := by
    obtain ⟨n, hn, h⟩ := (he.and h11).exists
    rw [← hn, fifthsBridgeMass, ite_eq_right h]
    exact le_max_right _ _
  rcases lt_or_ge s (21 / 50) with h | h
  · have htop := fifths_bridge_eleven_bound hP h420 (s := 21 / 50) le_rfl (by norm_num)
    have heq := profile_monotone hP.toIsProfile h.le
    obtain ⟨_, _, hL, hfull⟩ := fifths_bridge_eleven hP h420 (s := 21 / 50)
      le_rfl (by norm_num) (by linarith) ha'
    linarith [final_strict_of_full_label hP hL hfull (by linarith) h]
  rcases le_or_gt s (71 / 168) with h' | h'
  · have heq := (fifths_bridge_eleven_bound hP h420 h h').antisymm (hm₃.trans hm)
    exact ⟨by linarith, Or.inr (Or.inr ⟨h11, h, fifths_bridge_eleven hP h420 h h' heq ha'⟩)⟩
  have htop := fifths_bridge_eleven_bound hP h420 (s := 71 / 168) (by norm_num) le_rfl
  have hsite := profile_sub_le hP.toIsProfile h'.le
  obtain ⟨_, _, hL, hfull⟩ := fifths_bridge_eleven hP h420 (s := 71 / 168)
    (by norm_num) le_rfl (by linarith) ha'
  exact (final_no_full_zero hP hL (by norm_num) h' (by linarith) (by linarith) hfull).elim

end Erdos361.Reciprocal
