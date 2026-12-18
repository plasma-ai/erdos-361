module

public import Erdos361.Exact.TwoBandDoubledPrime
import Erdos361.Exact.TwoBandDoubledNine
import Erdos361.Exact.TwoBandDoubledReflection
import all Erdos361.UpperBound.Anchors.A15.DoubledEleven
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict doubled bounds at order eleven -/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.Reciprocal

open Shared T6 A15

/-- The order-eleven cap at normalized target 1, including all four repair rows. -/
theorem two_band_doubled_eleven : TwoBandDoubledPrime 11 := by
  intro U S P a H u E D hP hu hE hH ha hbudget T hT₀ hT hmiss htail hb
  classical
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = ((1 : ℕ) : ZMod 11) := by
    simpa only [Nat.cast_one] using hb
  refine two_band_doubled_cases (b := 1) D hP hu (by decide) (by decide) hE
    hH ha hbudget T hT₀ hT (by simpa only [Nat.cast_one] using hmiss) htail hb' ?_
  intro L A hLsub hLvalid hAsub hL hAset
  rcases exceptional_width_budget_or_alternative checked_eleven_doubled hLsub hLvalid hAsub with hnum | hrepair
  · exact Or.inl hnum
  · refine Or.inr ?_
    have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL t ht)
    have hAf (r : ℕ) (hr : r ∈ A) : r ∈ E := by rw [← hAset]; exact List.mem_toFinset.mpr hr
    have hwidth (r : ℕ) (hr : r ∈ A) : (exceptionalWidthScale : ℝ) * D.mass r ≤
        (exceptionalLabelWidth 11 1 L A r : ℝ) :=
      exceptional_mass_le_label_width D hP hu hH ha.le (by decide) (by decide) hbudget hLf hb' hAf (hAf r hr)
    have hz : D.mass 0 < (921 / 3080 - 27 / 1000 : ℝ) :=
      D.zero_mass.trans_lt (sub_lt_sub_left (lt_min ha (by norm_num)) _)
    have htotal := D.total.trans (congrArg (fun F : Finset ℕ => ∑ r ∈ insert 0 F, D.mass r) hAset).symm
    rcases eleven_repair_cases hrepair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h5 := hwidth 5 (by decide)
      have h6 := hwidth 6 (by decide)
      rw [show exceptionalLabelWidth 11 1 [0, 4, 5, 9, 10] [5, 6, 10] 5 = 3368379014000 by decide +kernel] at h5
      rw [show exceptionalLabelWidth 11 1 [0, 4, 5, 9, 10] [5, 6, 10] 6 = 636804047880 by decide +kernel] at h6
      have hword := eleven_word_width D hP hu hH hbudget (hLf 9 (by decide)) hb (![5, 10, 10])
        (fun i => by fin_cases i <;> apply hAf <;> decide) (by decide)
      norm_num [exceptionalWidthScale, Fin.sum_univ_three, Finset.sum_insert] at h5 h6 hword htotal ⊢
      linarith only [h5, h6, hword, hz, htotal]
    · have h5 := hwidth 5 (by decide)
      have h6 := hwidth 6 (by decide)
      rw [show exceptionalLabelWidth 11 1 [0, 4, 5, 9, 10] [4, 5, 6, 10] 5 = 3368379014000 by decide +kernel] at h5
      rw [show exceptionalLabelWidth 11 1 [0, 4, 5, 9, 10] [4, 5, 6, 10] 6 = 636804047880 by decide +kernel] at h6
      have hword := eleven_word_width D hP hu hH hbudget (hLf 9 (by decide)) hb (![4, 10])
        (fun i => by fin_cases i <;> apply hAf <;> decide) (by decide)
      norm_num [exceptionalWidthScale, Fin.sum_univ_two, Finset.sum_insert] at h5 h6 hword htotal ⊢
      linarith only [h5, h6, hword, hz, htotal]
    · have hEeq : E = ({8, 9, 10} : Finset ℕ) := by rw [← hAset]; decide
      have D' : DenseMassData U S P a (921 / 3080) 11 u ({8, 9, 10} : Finset ℕ) := hEeq ▸ D
      exact two_band_doubled_reflection D' hP hu hH ha hbudget
        (by simpa only [Nat.cast_ofNat] using hLf 7 (by decide)) hb
    · have h8 := hwidth 8 (by decide)
      have h10 := hwidth 10 (by decide)
      rw [show exceptionalLabelWidth 11 1 [0, 7, 8, 9, 10] [7, 8, 9, 10] 8 = 636804047880 by decide +kernel] at h8
      rw [show exceptionalLabelWidth 11 1 [0, 7, 8, 9, 10] [7, 8, 9, 10] 10 = 3567545982000 by decide +kernel] at h10
      have hword := eleven_word_width D hP hu hH hbudget (hLf 7 (by decide)) hb (![7, 9])
        (fun i => by fin_cases i <;> apply hAf <;> decide) (by decide)
      norm_num [exceptionalWidthScale, Fin.sum_univ_two, Finset.sum_insert] at h8 h10 hword htotal ⊢
      linarith only [h8, h10, hword, hz, htotal]


end Erdos361.Reciprocal
