module

public import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.General.PurityPacking
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sums from the shorter prefix at seven thirtieths

The ninth sum excludes all larger steps and parameters. Equality at
its upper endpoint fixes the minimum, mass and span simultaneously.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a p v : ℝ}

/-- The ninth sum either forces equality in the shorter prefix or
leaves a unit parameter with step one or two. -/
theorem fourth_short_ninth {d k : ℕ} {ρ : ZMod d}
    (ha : 1 / 10 ≤ a) (hf : (4 / 30 - a) / 3 ≤ p) (hdk : d * k ≤ 3)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hv : v ≤ 7 / 30 - 2 * a) (hl : (d : ℝ) * k * p ≤ v)
    (h₉ : (9 : ZMod d) * ρ = 0 →
      1 ≤ 9 * a + 2 * (k : ℝ) * v - (k : ℝ) * (k + 1) * d * p ∨
        9 * a + (9 - 2 * (k : ℝ)) * v + (k : ℝ) * (k + 1) * d * p ≤ 1) :
    (d = 1 ∧ k = 1 ∧ a = 1 / 10 ∧ p = 1 / 90 ∧ v = 1 / 90) ∨
    (k = 1 ∧ ρ = 1 ∧ ((d = 1 ∧ 1 ≤ 9 * a + 2 * v - 2 * p) ∨ d = 2)) := by
  have hd' := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk' := (Nat.le_mul_of_pos_left k hd).trans hdk
  interval_cases d <;> interval_cases k <;> try omega
  · specialize h₉ (Subsingleton.elim _ _)
    norm_num at hl h₉
    rcases h₉ with h | h
    · exact Or.inr ⟨rfl, Subsingleton.elim _ _, Or.inl ⟨rfl, by linarith⟩⟩
    · exact Or.inl ⟨rfl, rfl, by linarith, by linarith, by linarith⟩
  · specialize h₉ (Subsingleton.elim _ _)
    norm_num at hl h₉
    rcases h₉ with h | h <;> linarith
  · specialize h₉ (Subsingleton.elim _ _)
    norm_num at hl h₉
    rcases h₉ with h | h <;> linarith
  · rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) ρ with h | h
    · specialize h₉ (by rw [h, mul_zero])
      norm_num at hl h₉
      rcases h₉ with h | h <;> linarith
    · exact Or.inr ⟨rfl, h, Or.inr rfl⟩
  · specialize h₉ (by rw [show (9 : ZMod 3) = 0 by decide, zero_mul])
    norm_num at hl h₉
    rcases h₉ with h | h <;> linarith

/-- The double of a saturated first band fills the second band.
Trim both endpoints before using the density of the filled block. -/
theorem fourth_short_double (hP : StandingProfile U S P a)
    (hfill : ∀ L R : ℝ, 1 / 5 < L → R < 2 / 9 →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, L * n ≤ z → (z : ℝ) ≤ R * n → z ∈ S n) :
    P (2 / 9) - P (1 / 5) = 1 / 45 := by
  have hlim (t : ℝ) : Tendsto (fun n : ℕ => t * n / n) U (𝓝 t) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    exact (mul_div_cancel_right₀ t (Nat.cast_pos.mpr hn).ne').symm
  have hle := profile_sub_le hP.toIsProfile (show (1 : ℝ) / 5 ≤ 2 / 9 by norm_num)
  refine le_antisymm (by linarith only [hle]) ?_
  by_contra! h
  let ε := (1 / 45 - (P (2 / 9) - P (1 / 5))) / 3
  have he : 0 < ε := by unfold ε; linarith
  have he' : 2 * ε ≤ 1 / 45 := by
    unfold ε
    linarith [profile_monotone hP.toIsProfile (show (1 : ℝ) / 5 ≤ 2 / 9 by norm_num)]
  have hfull := profile_eq_add_of_filled hP.toIsProfile
    (s := 1 / 5 + ε) (σ := 2 / 9 - ε) (by linarith) (by linarith)
    (hlim (1 / 5 + ε / 2)) (hlim (2 / 9 - ε / 2)) (by linarith) (by linarith)
    (hfill (1 / 5 + ε / 2) (2 / 9 - ε / 2) (by linarith) (by linarith))
  have hl := profile_monotone hP.toIsProfile (show 1 / 5 ≤ 1 / 5 + ε by linarith)
  have hu := profile_monotone hP.toIsProfile (show 2 / 9 - ε ≤ 2 / 9 by linarith)
  have : 3 * ε = 1 / 45 - (P (2 / 9) - P (1 / 5)) := by unfold ε; linarith
  linarith

end Erdos361.Reciprocal
