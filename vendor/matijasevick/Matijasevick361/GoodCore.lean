/-
Excerpt of `erdos361/Erdos361/BasileGreedy.lean` from Principia Math's
Principia-Math-Solutions, committed there by ChristianKudeba on 2026-07-28, and
taken from its copy in matejasevick/erdos361 at
27f45e7f84894993c1471e952608319aebc53eee.
Released under the Apache 2.0 license as described in ../LICENSE-APACHE.

Modified for Lean v4.36.0. See the accompanying README.
-/
module

public import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

-- The upstream root declaration lives here to avoid global name conflicts.
namespace Erdos361Asymptotics

open Asymptotics Filter in
/-- `K·r₃(E+1) ≤ (ε/2)·E` eventually — Roth smallness in the shifted/scaled form the split needs. -/
lemma roth_small_nat (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ E₀ : ℕ, ∀ E : ℕ, E₀ ≤ E → (K : ℝ) * (rothNumberNat (E + 1) : ℝ) ≤ (ε / 2) * (E : ℝ) := by
  have hc : (0:ℝ) < ε / (4 * (K + 1)) := by positivity
  have hev := (Asymptotics.isLittleO_iff.mp rothNumberNat_isLittleO_id) hc
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 1, fun E hE => ?_⟩
  have h := hN₀ (E + 1) (by omega)
  rw [Real.norm_natCast, Real.norm_natCast] at h
  push_cast at h
  have hE1 : (1:ℝ) ≤ (E:ℝ) := by
    have : 1 ≤ E := le_trans (le_max_right _ _) hE; exact_mod_cast this
  have hKc : (K:ℝ) * (ε / (4 * (K + 1))) ≤ ε / 4 := by
    have hK1 : ((K:ℝ) + 1) ≠ 0 := by positivity
    have h1 : (K:ℝ) * (ε / (4 * (K + 1))) = ((K:ℝ) / ((K:ℝ) + 1)) * (ε / 4) := by
      field_simp
    rw [h1]
    have hfrac : (K:ℝ) / ((K:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hq : (0:ℝ) ≤ ε / 4 := by positivity
    calc ((K:ℝ) / ((K:ℝ) + 1)) * (ε / 4) ≤ 1 * (ε / 4) := by gcongr
      _ = ε / 4 := by ring
  calc (K : ℝ) * (rothNumberNat (E + 1) : ℝ)
      ≤ (K : ℝ) * (ε / (4 * (K + 1)) * ((E:ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((K:ℝ) * (ε / (4 * (K + 1)))) * ((E:ℝ) + 1) := by ring
    _ ≤ (ε / 4) * ((E:ℝ) + 1) := mul_le_mul_of_nonneg_right hKc (by positivity)
    _ ≤ (ε / 2) * (E:ℝ) := by nlinarith [hE1, hε]

end Erdos361Asymptotics
