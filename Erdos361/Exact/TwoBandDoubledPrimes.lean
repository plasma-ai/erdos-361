module

public import Erdos361.Exact.TwoBandDoubledPrime
import Erdos361.Exact.TwoBandDoubledNine
import Erdos361.UpperBound.Anchors.A15.DoubledThirteen
import Erdos361.UpperBound.Anchors.A15.DoubledSeventeen
import Erdos361.UpperBound.Anchors.A15.DoubledNineteen
import Erdos361.UpperBound.Anchors.A15.DoubledNineteen.Coverage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict doubled bounds at orders thirteen, seventeen and nineteen -/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.Reciprocal

open Shared T6 A15

/-- The normalized order-thirteen profile cap, including its two word charges. -/
theorem two_band_doubled_thirteen : TwoBandDoubledPrime 13 := by
  intro U S P a H u E D hP hu hE hH ha hbudget T hT₀ hT hmiss htail hb
  classical
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 13) * (n : ZMod 13) = ((1 : ℕ) : ZMod 13) := by
    simpa only [Nat.cast_one] using hb
  refine two_band_doubled_cases (b := 1) D hP hu (by decide) (by decide) hE
    hH ha hbudget T hT₀ hT (by simpa only [Nat.cast_one] using hmiss) htail hb' ?_
  intro L A hLsub hLvalid hAsub hL hAset
  rcases exceptional_width_budget_or_alternative checked_thirteen_doubled hLsub hLvalid hAsub with hnum | hrepair
  · exact Or.inl hnum
  · refine Or.inr ?_
    have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL t ht)
    have hAf (r : ℕ) (hr : r ∈ A) : r ∈ E := by rw [← hAset]; exact List.mem_toFinset.mpr hr
    have hwidth (r : ℕ) (hr : r ∈ A) : (exceptionalWidthScale : ℝ) * D.mass r ≤
        (exceptionalLabelWidth 13 1 L A r : ℝ) :=
      exceptional_mass_le_label_width D hP hu hH ha.le (by decide) (by decide) hbudget hLf hb' hAf (hAf r hr)
    have hz : D.mass 0 < (921 / 3080 - 27 / 1000 : ℝ) :=
      D.zero_mass.trans_lt (sub_lt_sub_left (lt_min ha (by norm_num)) _)
    have htotal := D.total.trans (congrArg (fun F : Finset ℕ => ∑ r ∈ insert 0 F, D.mass r) hAset).symm
    simp only [thirteenDoubledRepair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrepair
    rcases hrepair with ⟨rfl, rfl | rfl⟩
    · have h11 := hwidth 11 (by decide)
      have h12 := hwidth 12 (by decide)
      rw [show exceptionalLabelWidth 13 1 [0, 8, 9, 10, 11, 12] [9, 10, 11, 12] 11 = 2372544174000 by decide +kernel] at h11
      rw [show exceptionalLabelWidth 13 1 [0, 8, 9, 10, 11, 12] [9, 10, 11, 12] 12 = 3866296434000 by decide +kernel] at h12
      have hword := exceptional_tail_word_width D hP hu hH hbudget (hLf 8 (by decide)) hb' (![9, 10])
        (fun i => by fin_cases i <;> apply hAf <;> decide) (by decide)
      norm_num [exceptionalWidthScale, Fin.sum_univ_two, Finset.sum_insert] at h11 h12 hword htotal ⊢
      linarith only [h11, h12, hword, hz, htotal]
    · have h8 := hwidth 8 (by decide)
      have h9 := hwidth 9 (by decide)
      have h10 := hwidth 10 (by decide)
      have h11 := hwidth 11 (by decide)
      rw [show exceptionalLabelWidth 13 1 [0, 8, 9, 10, 11, 12] [8, 9, 10, 11, 12] 8 = 636804047880 by decide +kernel] at h8
      rw [show exceptionalLabelWidth 13 1 [0, 8, 9, 10, 11, 12] [8, 9, 10, 11, 12] 9 = 636804047880 by decide +kernel] at h9
      rw [show exceptionalLabelWidth 13 1 [0, 8, 9, 10, 11, 12] [8, 9, 10, 11, 12] 10 = 1273608095760 by decide +kernel] at h10
      rw [show exceptionalLabelWidth 13 1 [0, 8, 9, 10, 11, 12] [8, 9, 10, 11, 12] 11 = 1273608095760 by decide +kernel] at h11
      have hword := exceptional_tail_word_width D hP hu hH hbudget (hLf 8 (by decide)) hb' (![8, 12, 12])
        (fun i => by fin_cases i <;> apply hAf <;> decide) (by decide)
      norm_num [exceptionalWidthScale, Fin.sum_univ_three, Finset.sum_insert] at h8 h9 h10 h11 hword htotal ⊢
      linarith only [h8, h9, h10, h11, hword, hz, htotal]


/-- The normalized order-seventeen profile cap, including its one word charge. -/
theorem two_band_doubled_seventeen : TwoBandDoubledPrime 17 := by
  intro U S P a H u E D hP hu hE hH ha hbudget T hT₀ hT hmiss htail hb
  classical
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 17) * (n : ZMod 17) = ((1 : ℕ) : ZMod 17) := by
    simpa only [Nat.cast_one] using hb
  refine two_band_doubled_cases (b := 1) D hP hu (by decide) (by decide) hE
    hH ha hbudget T hT₀ hT (by simpa only [Nat.cast_one] using hmiss) htail hb' ?_
  intro L A hLsub hLvalid hAsub hL hAset
  rcases exceptional_width_budget_or_pruned_alternative checked_seventeen_doubled hLsub hLvalid hAsub with hnum | hrepair
  · exact Or.inl hnum
  · refine Or.inr ?_
    have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL t ht)
    have hAf (r : ℕ) (hr : r ∈ A) : r ∈ E := by rw [← hAset]; exact List.mem_toFinset.mpr hr
    have hwidth (r : ℕ) (hr : r ∈ A) : (exceptionalWidthScale : ℝ) * D.mass r ≤
        (exceptionalLabelWidth 17 1 L A r : ℝ) :=
      exceptional_mass_le_label_width D hP hu hH ha.le (by decide) (by decide) hbudget hLf hb' hAf (hAf r hr)
    have hz : D.mass 0 < (921 / 3080 - 27 / 1000 : ℝ) :=
      D.zero_mass.trans_lt (sub_lt_sub_left (lt_min ha (by norm_num)) _)
    have htotal := D.total.trans (congrArg (fun F : Finset ℕ => ∑ r ∈ insert 0 F, D.mass r) hAset).symm
    simp only [seventeenDoubledRepair, Bool.and_eq_true, beq_iff_eq] at hrepair
    rcases hrepair with ⟨rfl, rfl⟩
    have h14 := hwidth 14 (by decide)
    have h15 := hwidth 15 (by decide)
    have h16 := hwidth 16 (by decide)
    rw [show exceptionalLabelWidth 17 1 [0, 10, 11, 12, 13, 14, 15, 16] [12, 13, 14, 15, 16] 14 =
      2211218929920 by decide +kernel] at h14
    rw [show exceptionalLabelWidth 17 1 [0, 10, 11, 12, 13, 14, 15, 16] [12, 13, 14, 15, 16] 15 =
      3119420304000 by decide +kernel] at h15
    rw [show exceptionalLabelWidth 17 1 [0, 10, 11, 12, 13, 14, 15, 16] [12, 13, 14, 15, 16] 16 =
      4239734499000 by decide +kernel] at h16
    have hword := exceptional_tail_word_width D hP hu hH hbudget (hLf 10 (by decide)) hb' (![12, 13])
      (fun i => by fin_cases i <;> apply hAf <;> decide) (by decide)
    norm_num [exceptionalWidthScale, Fin.sum_univ_two, Finset.sum_insert] at h14 h15 h16 hword htotal ⊢
    linarith only [h14, h15, h16, hword, hz, htotal]


/-- The raw physical order-nineteen cap follows from the pruned census. -/
theorem two_band_doubled_nineteen : TwoBandDoubledPrime 19 := by
  intro U S P a H u E D hP hu hE hH ha hbudget T hT₀ hT hmiss htail hb
  refine two_band_doubled_cases (b := 1) D hP hu (by decide) (by decide) hE
    hH ha hbudget T hT₀ hT (by simpa only [Nat.cast_one] using hmiss) htail
    (by simpa only [Nat.cast_one] using hb) ?_
  intro L A hLsub hLvalid hAsub _ _
  obtain ⟨M, hM, hp⟩ := nineteenDoubledTails_cover hLsub hLvalid
  have hcheck := List.all_eq_true.mp checked_nineteen_doubled M hM
  rw [exceptionalAllowed_tail_perm hp] at hAsub
  have h := exceptional_width_budget_or_tail_alternative (alternative := fun _ _ => false) hcheck hAsub
  rw [exceptionalWidthTotal_tail_perm hp]
  exact Or.inl (h.resolve_right Bool.false_ne_true)


end Erdos361.Reciprocal
