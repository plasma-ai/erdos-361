module

import all Erdos361.UpperBound.Rows.Row1.EarlyProjection

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Rows.Row19.Strips
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The first strip at equality -/

@[expose] public section

open Filter

namespace Erdos361.Row1.FirstPlateau

open Shared

private theorem early_conductor_numeric {e k : ℕ} {D : ℝ}
    (he : e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13)
    (hk : k ≤ Row19.conductorTop e) (hD : 0 ≤ D) (hD' : D ≤ 9 / 140) :
    max (79 / 280 - D / 2) (D / 2) + k * (79 / 280) -
      (1 - D) * Row19.conductorRank e k < (e : ℝ) * (1 / 20) := by
  rw [max_eq_left (by linarith)]
  rcases he with rfl | rfl | rfl | rfl <;> norm_num [Row19.conductorTop] at hk <;>
    interval_cases k <;> norm_num [Row19.conductorRank, primeConductorRankBound] <;>
    linarith only [hD, hD']

private theorem early_conductor_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {e : ℕ} (he : e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13)
    (htail : LabelTail U S e 0 (9 / 140)) : P (79 / 280) < 1 / 20 := by
  have hguard : e ∈ Row19.lowGuards := by
    rcases he with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨D, k, hD, hD', hk, hwidth⟩ := Row19.profile_le_of_conductor hP h420
    (Row19.conductorOrder_of_mem hguard) (by norm_num : (0 : ℝ) ≤ 79 / 280)
    (by norm_num) (by norm_num) htail
  have he' : (0 : ℝ) < e := by rcases he with rfl | rfl | rfl | rfl <;> norm_num
  exact lt_of_mul_lt_mul_left (hwidth.trans_lt (early_conductor_numeric he hk hD hD')) he'.le

/-- A positive minimum above the vanishing range permits the 32-fold version of the
early projection comparison. Any excess over the one-sixteenth rate creates a zero-label
tail at order 8, 9, 11 or 13. -/
theorem strip_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 280 ≤ a)
    (hex : 1 / 20 ≤ P (79 / 280)) (ht : 0 ≤ t) (ht' : t ≤ 79 / 280 - (1 + a) / 4) :
    windowMass P a t ≤ a / 16 := by
  have hpair := Row19.windowMass_pair_le_of_guards (m := 8) (C := 1 / 8) (E := {8, 9, 11, 13})
    hP (by linarith) h420 (by norm_num) ht le_rfl (by norm_num; linarith)
    (fun e k he hp hkEven => by
      obtain ⟨n, hdiv, hnd, hk₂, hbound⟩ := hp.bound
      have hmissing : ¬ e ∣ 420 := fun h => hnd (h.trans hdiv)
      have hf := Row19.one_le_fixedPointCorrection (e := e) hdiv
      have hkEven' := hkEven rfl
      by_cases h₁ : 8 * k ≤ e
      · left
        have hcast : (8 : ℝ) * k ≤ e := by exact_mod_cast h₁
        linarith
      · have hk : k = 2 := by
          obtain ⟨w, hw⟩ := hkEven'
          omega
        have he₈ : 8 ≤ e := by
          by_contra! h
          interval_cases e <;> exact hmissing (by decide)
        have horder : e ∈ ({8, 9, 11, 13} : Finset ℕ) := by
          have hsmall : e < 16 := by omega
          interval_cases e <;> first | exact False.elim (hmissing (by decide)) | decide
        have heReal : (8 : ℝ) ≤ e := by exact_mod_cast he₈
        exact Or.inr ⟨by rw [hk]; norm_num; linarith, horder⟩)
    (fun e he htail => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      exact hex.not_gt (early_conductor_bound hP h420 he
        (Row19.labelTail_mono htail (by linarith))))
  linarith

end Erdos361.Row1.FirstPlateau
