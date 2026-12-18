module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourSmallRightLev
import Erdos361.Exact.FourSmallRightPair
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row18.LeftMiddle
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.SmallTicket
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum scales below a third of the cutoff above two fifths

A reverse pair leaves three full windows. The two mixed triples
then force a dense prefix, except in the range where reflecting
the final shell gives a strict bound directly.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row18

/-- On the open interval above two fifths, the quarter bound is
strict at every positive scale below a third of the cutoff. -/
theorem four_small_right {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hs0 : 2 / 5 < s) (hs1 : s < 5 / 12) (has : a < s / 3)
    (hmass : s / 4 ≤ P s) : False := by
  obtain ⟨hlo, hD⟩ := four_small_right_range hP hS ha hs0 hs1 has hmass
  have h210 := hS.mono fun _ hn => hn.1
  have hpair (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : 2 * (u + v) ≤ 1 + a) :
      P u - P (u - a) + (P v - P (v - a)) ≤ a / 2 :=
    four_small_right_pair hP hS ha hs0.le (by linarith) hmass hu hv hbud (by linarith)
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale z hz
  have e₂ : s - a - a = s - 2 * a := by ring
  have e₃ : s - 2 * a - a = s - 3 * a := by ring
  have hz3 := hzero (s - 3 * a) (by linarith)
  have hQ : P (s - a) ≤ a / 2 := by
    have h := hpair (s - 2 * a) (s - a) (by linarith) (by linarith) (by linarith)
    rw [e₃, e₂, hz3] at h
    linarith
  have htop : P s - P (s - a) ≤ a / 2 := T3.windowMass_le_half hP ha (by linarith)
  -- Reflect the final shell when the minimum exceeds (1 - s) / 5.
  by_cases ha₅ : (1 - s) / 5 < a
  · let t := (1 + 3 * a) / 4
    have hp := hpair (t - a) t (by dsimp [t]; linarith) (by dsimp [t]; linarith)
      (by dsimp [t]; linarith)
    rw [hzero (t - a - a) (by dsimp [t]; linarith)] at hp
    have hsh := T3.shell_le_of_reflect (s := s) (δ := s - t) 2 hP
      (by dsimp [t]; linarith) (by dsimp [t]; linarith)
    rw [sub_sub_cancel] at hsh
    push_cast at hsh
    have hlt : max (s - (1 - 2 * a) / 2) ((1 - 2 * a) / 2 - s + (s - t)) <
        s / 4 - a / 2 := max_lt (by linarith) (by dsimp [t]; linarith)
    linarith
  -- An excess in the first mixed triple forces a prefix of density at most one eighth.
  have htripleU (δ : ℝ) (hδ : 0 < δ) (hU : P s + P (s - a) - 2 * P (s - 2 * a) = a + δ) :
      ∀ τ : ℝ, a ≤ τ → τ ≤ 1 → τ < 1 - 3 * s + 4 * a + 8 * δ → 8 * P τ ≤ τ - a := by
    intro τ h₁ h₂ h₃
    refine triple_pure hP h210 ha (t₀ := s) (t₁ := s - a) (t₂ := s - a) le_rfl (by linarith)
      (by linarith) (by linarith) (by linarith) hδ ?_ τ h₁ h₂ (by linarith)
    simp only [windowMass]
    rw [e₂]
    linarith
  rcases le_or_gt a ((4 * s - 1) / 6) with ha₁ | ha₁
  · let g := max 0 ((27 * s - 33 * a - 7) / 56)
    have hg : 0 ≤ g := le_max_left ..
    have hg' : (27 * s - 33 * a - 7) / 56 ≤ g := le_max_right ..
    have hbound : P s + P (s - a) - 2 * P (s - 2 * a) ≤ a + g := by
      by_contra! hU
      have hpure := htripleU (P s + P (s - a) - 2 * P (s - 2 * a) - a) (by linarith) (by ring)
      let v := (P s + P (s - a) - 2 * P (s - 2 * a) - a + g) / 2
      have hvg : g < v := by dsimp [v]; linarith
      have hv : a + v < P s + P (s - a) - 2 * P (s - 2 * a) := by dsimp [v]; linarith
      set τ := min (s - a) (1 - 3 * s + 4 * a + 8 * v) with hτ
      have hτ₁ : τ ≤ s - a := min_le_left _ _
      have hτ₂ : τ ≤ 1 - 3 * s + 4 * a + 8 * v := min_le_right _ _
      have h8 := hpure τ (le_min (by linarith) (by linarith)) (by linarith) (by linarith)
      have hsub := profile_sub_le hP.toIsProfile hτ₁
      rcases min_cases (s - a) (1 - 3 * s + 4 * a + 8 * v) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    have hp : (s - 3 * a) / 8 < P (s - 2 * a) := by
      have : g < (s - 3 * a) / 4 := max_lt (by linarith) (by linarith)
      linarith
    have hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a + (4 * s - 1 - 6 * a) / 8 := by
      by_contra! hV
      have h8 := triple_pure hP h210 ha (t₀ := s) (t₁ := s) (t₂ := s - 2 * a)
        (δ := 2 * (P s - P (s - a)) + P (s - 2 * a) - a) (by linarith) le_rfl (by linarith)
        (by linarith) (by linarith) (by linarith)
        (by simp only [windowMass]; rw [e₃, hz3]; ring) (s - 2 * a) (by linarith)
        (by linarith) (by linarith)
      linarith
    have : g < s / 4 + 1 / 4 - 3 * a := max_lt (by linarith) (by linarith)
    linarith
  · have h2 := h210.mono fun _ hn => (by decide : 2 ∣ 210).trans hn
    have hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a := by
      have h := twoTop_le hP h2 (leastPositive_actualPeriod hP ha) (t := s) (t' := s - 2 * a)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      simp only [windowMass] at h
      rw [e₃, hz3] at h
      linarith
    have hU : P s + P (s - a) - 2 * P (s - 2 * a) ≤ a := by
      by_contra! hU
      have hpure := htripleU (P s + P (s - a) - 2 * P (s - 2 * a) - a) (by linarith) (by ring)
      have h₂ := hpure (s - 2 * a) (by linarith) (by linarith) (by linarith)
      have h₁ := hpure (s - a) (by linarith) (by linarith) (by linarith)
      linarith
    exact four_small_right_lev hP hS hs0 hs1 hD (le_of_not_gt ha₅) (by linarith)

end Erdos361.Reciprocal
