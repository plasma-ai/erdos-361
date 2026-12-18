module

public import Erdos361.Exact.FifthsBridgeControl
import Erdos361.Exact.FifthsBridgeRound
import Erdos361.Exact.FifthsBridgeTruncated
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row5.Mid
import Erdos361.UpperBound.Rows.Row5.PairCap
import Erdos361.UpperBound.Rows.Row23.Main
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-eleven profile on the first closed ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem fifths_bridge_eleven_bound (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n : ℕ in U, 420 ∣ n) (hs : 21 / 50 ≤ s) (hs' : s ≤ 71 / 168) :
    P s ≤ (5 * s - 1) / 11 := by
  have h := Row23.holds s (by norm_num; exact hs) (by norm_num; exact hs')
  norm_num at h
  have hu := profileLeOfThreshold U S P 420 s _ hP.toIsProfile (by linarith)
    (hd.and hP.omits) h
  linarith

theorem fifths_bridge_plateau_bound (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha : 3 / 70 ≤ a ∨ ∀ᶠ n in U, 11 ∣ n) :
    P (59 / 140) ≤ 1 / 10 := by
  rcases ha with h | h
  · exact Row5.profile_le_A4 Row5.fullCap420 Row5.middleBounds hP hd h
  have h' := Row5.holds (59 / 140) (by norm_num) (by norm_num)
  norm_num at h'
  have h4620 : ∀ᶠ n in U, 4620 ∣ n := (hd.and h).mono fun n hn => by omega
  exact profileLeOfThreshold U S P 4620 _ _ hP.toIsProfile (by norm_num) (h4620.and hP.omits) h'

theorem fifths_bridge_eleven (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168)
    (heq : P s = (5 * s - 1) / 11) (ha : a ≤ 3 / 70) :
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s := by
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) 11
  refine ⟨μ, lam, hL, ?_⟩
  by_cases h : LabelTail U S 11 0 (1 - 2 * s)
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact (fifths_bridge_prime hP (Or.inl rfl) hL hs₀ hs₁ heq (by linarith) le_rfl
      (fun h => by omega) h).2
  have hex := fifths_bridge_exclusions hP hd hs₀ hs₁ heq h
  exfalso
  rcases le_or_gt a (1 / 400) with h₀ | h₀
  · exact fifths_bridge_small hP hd h₀ hs₀ hs₁ heq hex
  rcases le_or_gt a (17 / 2000) with h₁ | h₁
  · exact fifths_bridge_round_windows hP hd hs₀ hs₁ (by linarith) h₁ heq hex
  exact fifths_bridge_truncated hP hd hs₀ hs₁ h₁ ha heq hex

theorem fifths_bridge_interior (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 21 / 50 < s) (hs₁ : s < 71 / 168)
    (hm : (5 * s - 1) / 11 ≤ P s) :
    P s = (5 * s - 1) / 11 ∧
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s := by
  have heq := (fifths_bridge_eleven_bound hP hd hs₀.le hs₁.le).antisymm hm
  refine ⟨heq, fifths_bridge_eleven hP hd hs₀.le hs₁.le heq ?_⟩
  by_contra! h
  have := fifths_bridge_plateau_bound hP hd (Or.inl h.le)
  rcases le_total s (59 / 140) with h | h
  · linarith [profile_monotone hP.toIsProfile h]
  · linarith [profile_sub_le hP.toIsProfile h]

end Erdos361.Reciprocal
