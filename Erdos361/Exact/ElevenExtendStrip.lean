module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.ElevenExtendRetained
import Erdos361.Exact.ElevenExtendRetainedPower
import Erdos361.Exact.SevenEndDonorProjection
import Erdos361.UpperBound.Rows.T5b.Reverse
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Shorter prefixes with a full terminal interval at eleven thirty-sixths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Three top slots and one lower slot bound the mass below the
top window. When the top just touches the full interval, raise
one slot slightly and lower the last slot by the same amount. -/
private theorem eleven_extend_strip_last (hP : StandingProfile U S P a)
    (hm : P (11 / 36) = 1 / 18) (htail : P (11 / 36) - P (67 / 220) = 11 / 36 - 67 / 220)
    (ha : 6 / 55 ≤ a) (hb : a < 5 / 36)
    {t : ℝ} (hl : 67 / 220 ≤ t) (hu : t ≤ 11 / 36) (hbudget : 4 * t - a ≤ 1 + a) :
    (3 * (t - 1 / 4) - a) / 2 ≤ P (t - a) := by
  have ha₀ : 0 < a := by linarith
  have htop : t - 1 / 4 ≤ P t := by linarith [profile_sub_le hP.toIsProfile hu]
  apply le_of_forall_pos_le_add
  intro ε hε
  let v := min (11 / 36) (t + ε)
  have hv : 67 / 220 < v := lt_min (by norm_num) (by linarith)
  have hv₀ : t ≤ v := le_min hu (show t ≤ t + ε by linarith)
  have hv₁ : v ≤ 11 / 36 := min_le_left _ _
  have hv₂ : v ≤ t + ε := min_le_right _ _
  have hfill : P v - P (67 / 220) = v - 67 / 220 := by
    linarith [profile_sub_le hP.toIsProfile hv.le, profile_sub_le hP.toIsProfile hv₁]
  let u := t - a - (v - t)
  have hu₀ : 0 ≤ u := by unfold u; linarith
  have hu₁ : u ≤ t - a := by unfold u; linarith
  have ht₀ : 0 ≤ t := by linarith
  have hv' : 0 ≤ v := by linarith
  have h := seven_end_projection hP ha₀ (by norm_num) hv hfill (by decide : 2 ≤ 4)
    ![v, t, t, u] 0 rfl (by intro i; fin_cases i <;> simp [hv', ht₀, hu₀])
    (by simp [Fin.sum_univ_four, u]; linarith)
  simp [Fin.sum_univ_four] at h
  have hw := (windowMassBounds U S P _ a hP.toIsProfile (leastPositive_actualPeriod hP ha₀)).1 hv₀
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (u - a) (by linarith)
  have hd := profile_sub_le hP.toIsProfile hu₁
  unfold windowMass at h hw
  unfold u at *
  linarith

/-- The doubled strip and sixth power give the first prefix.
The two middle ranges use a pair and the last two use four slots. -/
theorem eleven_extend_strips (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (11 / 36) = 1 / 18) (htail : P (11 / 36) - P (67 / 220) = 11 / 36 - 67 / 220)
    (ha : 327 / 5000 ≤ a) (hb : a < 5 / 36) :
    (a ≤ 4 / 55 ∧ a / 12 ≤ P (1 / 2 - 11 / 36 - 3 * a / 2)) ∨
    (4 / 55 ≤ a ∧ a ≤ 2 / 27 ∧ 67 / 220 - 1 / 4 - a / 2 ≤ P (67 / 220 - 2 * a)) ∨
    (2 / 27 ≤ a ∧ a < 6 / 55 ∧ 11 / 36 - 1 / 4 - a / 2 ≤ P (11 / 36 - 2 * a)) ∨
    (6 / 55 ≤ a ∧ a ≤ 1 / 9 ∧ (3 * (67 / 220 - 1 / 4) - a) / 2 ≤ P (67 / 220 - a)) ∨
    (1 / 9 ≤ a ∧ (3 * (11 / 36 - 1 / 4) - a) / 2 ≤ P (11 / 36 - a)) := by
  have ha₀ : 0 < a := by linarith
  have h420 := hS.mono fun _ hn => hn.1
  have hpair {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : 2 * (u + v) ≤ 1 + a) :=
    eleven_extend_pair hP h420 (by norm_num) (by norm_num) (by norm_num) htail
      (leastPositive_actualPeriod hP ha₀) hu hv hbud
  rcases le_total a (4 / 55) with h | h
  · refine Or.inl ⟨h, ?_⟩
    have hp := hpair (u := 11 / 36) (v := (1 + a) / 2 - 11 / 36)
      (by norm_num) (by linarith) (by linarith)
    have hsix : windowMass P a (11 / 36 - 2 * a) ≤ (1 / 6) * a := by
      have hpow := eleven_extend_power hP h420 (by norm_num) (by norm_num) (by norm_num) htail
        (u := 11 / 36 - 2 * a) (h := 6) (leastPositive_actualPeriod hP ha₀)
        (by decide) (by decide) (by linarith) (by linarith) (by norm_num; linarith)
      norm_num at hpow
      linarith
    have hscore := T5b.shortPrefix_bound hP ha₀ (by linarith) (by linarith) hp hsix
    linarith
  right
  have hmid {t : ℝ} (ht : 67 / 220 ≤ t) (ht' : t ≤ 11 / 36)
      (hbud : 4 * t - 2 * a ≤ 1 + a) : t - 1 / 4 - a / 2 ≤ P (t - 2 * a) := by
    have hp := hpair (u := t) (v := t - a) (by linarith) (by linarith) (by linarith)
    unfold windowMass at hp
    rw [show t - a - a = t - 2 * a by linarith] at hp
    linarith [profile_sub_le hP.toIsProfile ht']
  rcases le_total a (2 / 27) with h' | h'
  · exact Or.inl ⟨h, h', hmid le_rfl (by norm_num) (by linarith)⟩
  right
  rcases lt_or_ge a (6 / 55) with h₀ | h₀
  · exact Or.inl ⟨h', h₀, hmid (by norm_num) le_rfl (by linarith)⟩
  right
  rcases le_total a (1 / 9) with h₁ | h₁
  · exact Or.inl ⟨h₀, h₁, eleven_extend_strip_last hP hm htail h₀ hb le_rfl
      (by norm_num) (by linarith)⟩
  exact Or.inr ⟨h₁, eleven_extend_strip_last hP hm htail h₀ hb (by norm_num)
    le_rfl (by linarith)⟩

end Erdos361.Reciprocal
