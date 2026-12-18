module

public import Erdos361.Exact.FourthProfileDefs
import Erdos361.Exact.FifthsStability
import Erdos361.Exact.FinalSwitchProfile
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row17.ZeroClass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Extending the small-minimum classifications to both sides of a ramp

A full zero class meets every shorter terminal interval. Its fullness
persists to one half, so a saturated interval on the right supplies
a target residue whose complement is a sum of two zero-label terms.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s l b : ℝ} {p : ℕ}

/-- A full zero class prevents slope one immediately to the right. -/
private theorem fourth_no_extension [NeZero p] {μ lam : ZMod p → ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 0 < leastPositive (S n))
    (ha : 0 ≤ a) (hb : 0 < b) (hbs : b < s) (hu : s < 1 / 4)
    (hL : LabelProfile U S b p μ lam) (he : μ 0 = b)
    (hf : P s - P b = s - b) : False := by
  obtain ⟨ν, κ, hK, hz⟩ := (full_zero_label_at hP hS ha hb hL he
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).2
  have hp := NeZero.pos p
  obtain ⟨y, Y, hy, hY, hlo, hhi⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop hb.le)
    (tendsto_floor_mul_div hP.le_atTop (hb.trans hbs).le)
    hbs (fun n => (n : ZMod p)) (by
      rw [show s - b - P s + P b = 0 by linarith]
      exact div_pos (by linarith) (Nat.cast_pos.mpr hp))
  let v : ℕ → ℤ := fun n => (n : ℤ) - y n
  have ho : ∀ᶠ n in U, ¬ MemInt (S n) (v n) ∧ (p : ℤ) ∣ v n := by
    filter_upwards [hy, hP.omits] with n hyn hn
    refine ⟨not_memInt_sub hn hyn.1, ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [v, hyn.2]
  have hv : Tendsto (fun n => (v n : ℝ) / n) U (𝓝 (1 - Y)) := by
    refine (tendsto_const_nhds.sub hY).congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [v, sub_div, div_self hn']
  have h := Row17.zeroClass_reflection hP.le_atTop hp (by norm_num) hK ho hv
  exact (h.trans_lt (max_lt (by linarith) (by linarith))).ne hz

/-- At small minima a saturated prime class persists only within the
closed ramp. This includes both endpoints. -/
theorem fourth_prime_case [NeZero p] (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 0 < leastPositive (S n)) (ha : 0 ≤ a)
    (hl : 1 / 5 < s) (hu : s < 1 / 4) (hp : p ≠ 9) (hlb : 0 < l) (hlu : l ≤ b)
    (hf₁ : (3 * l - 3 / ((p : ℝ) - 1)) / p = 1 / 30)
    (hf₂ : (3 * b - 3 / ((p : ℝ) - 1)) / p = b - 1 / 5)
    (hramp : ∀ t : ℝ, l ≤ t → t ≤ b → (3 * t - 3 / ((p : ℝ) - 1)) / p ≤ P t →
      P t = (3 * t - 3 / ((p : ℝ) - 1)) / p ∧
        ∃ μ lam : ZMod p → ℝ, LabelProfile U S t p μ lam ∧ μ 0 = t)
    (hm : fourthProfileMass s p l b ≤ P s) :
    P s = fourthProfileMass s p l b ∧ FourthProfileShape U S P s p l b := by
  unfold fourthProfileMass at hm ⊢
  rw [ite_eq_right hp] at hm ⊢
  by_cases h : s < l
  · rw [ite_eq_left h] at hm
    have hle := profile_monotone hP.toIsProfile h.le
    obtain ⟨he, μ, lam, hL, hz⟩ := hramp l le_rfl hlu (hf₁.le.trans (hm.trans hle))
    linarith only [hm, he, hf₁, final_strict_of_full_label hP hL hz (by linarith) h]
  rw [ite_eq_right h] at hm ⊢
  by_cases h' : b < s
  · rw [ite_eq_left h'] at hm
    have hle := profile_sub_le hP.toIsProfile h'.le
    obtain ⟨he, μ, lam, hL, hz⟩ := hramp b hlu le_rfl (by linarith only [hm, hf₂, hle])
    exact (fourth_no_extension hP hS ha (hlb.trans_le hlu) h' hu hL hz
      (by linarith only [hm, hf₂, hle, he])).elim
  rw [ite_eq_right h'] at hm ⊢
  have hs := le_of_not_gt h
  have hs' := le_of_not_gt h'
  obtain ⟨he, hfull⟩ := hramp s hs hs' hm
  exact ⟨he, Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, hs', hp, hfull⟩)))⟩

/-- At the common join the same strict inequalities force the
modulo-nine alternative to occur only at seven thirtieths. -/
theorem fourth_nine_case (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 0 < leastPositive (S n)) (ha : 0 ≤ a)
    (hl : 1 / 5 < s) (hu : s < 1 / 4)
    (hzero : 1 / 30 ≤ P (7 / 30) → P (7 / 30) = 1 / 30 ∧
      ∃ μ lam : ZMod 9 → ℝ, LabelProfile U S (7 / 30) 9 μ lam ∧ μ 0 = 7 / 30 ∧
        ∃ r : ZMod 9, IsUnit r ∧ (∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * r) ∧
          μ r = 7 / 30 - 1 / 6 ∧ lam r = 1 / 6)
    (hm : fourthProfileMass s 9 (7 / 30) (7 / 30) ≤ P s) :
    P s = fourthProfileMass s 9 (7 / 30) (7 / 30) ∧
      FourthProfileShape U S P s 9 (7 / 30) (7 / 30) := by
  rcases lt_trichotomy s (7 / 30) with h | h | h
  · rw [fourthProfileMass, ite_eq_left h] at hm
    obtain ⟨he, μ, lam, hL, hz, _⟩ := hzero
      (hm.trans (profile_monotone hP.toIsProfile h.le))
    linarith only [hm, he, final_strict_of_full_label hP hL hz (by linarith) h]
  · subst s
    simp only [fourthProfileMass, lt_self_iff_false, ite_false, ite_true] at hm ⊢
    obtain ⟨he, hfull⟩ := hzero hm
    exact ⟨he, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hfull⟩))))⟩
  · rw [fourthProfileMass, ite_eq_right h.not_gt, ite_eq_left h] at hm
    have hle := profile_sub_le hP.toIsProfile h.le
    obtain ⟨he, μ, lam, hL, hz, _⟩ := hzero (by linarith only [hm, hle])
    exact (fourth_no_extension hP hS ha (by norm_num) h hu hL hz (by linarith)).elim

end Erdos361.Reciprocal
