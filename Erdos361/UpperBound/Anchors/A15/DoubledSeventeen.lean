module

public import Erdos361.UpperBound.Anchors.A15.DoubledPrimeSupport
public import Erdos361.UpperBound.Anchors.A15.DoubledSmallPrimeChecker
public import Erdos361.UpperBound.Anchors.A15.DoubledExceptionalPruned
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The exceptional doubled cap at order seventeen -/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.A15

open Shared T6

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
/-- The normalized order-seventeen census with its one certified repair. -/
theorem checked_seventeen_doubled :
    checkPrunedExceptionalDoubledTargetWith 17 1 seventeenDoubledRepair = true := by
  decide +kernel

/-- The normalized order-seventeen profile cap, including its one word charge. -/
theorem normalized_seventeen_doubled_tail_cap : NormalizedPrimeDoubledTailCap 17 := by
  intro U S P a H u E D hP hu hE hH ha hbudget T hT₀ hT hmiss htail hb
  classical
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 17) * (n : ZMod 17) = ((1 : ℕ) : ZMod 17) := by
    simpa only [Nat.cast_one] using hb
  refine profile_le_of_exceptional_doubled_tail_cases (b := 1) D hP hu (by decide) (by decide) hE
    hH ha hbudget T hT₀ hT (by simpa only [Nat.cast_one] using hmiss) htail hb' ?_
  intro L A hLsub hLvalid hAsub hL hAset
  rcases exceptional_width_budget_or_pruned_alternative checked_seventeen_doubled hLsub hLvalid hAsub with hnum | hrepair
  · exact Or.inl hnum
  · refine Or.inr ?_
    have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL t ht)
    have hAf (r : ℕ) (hr : r ∈ A) : r ∈ E := by rw [← hAset]; exact List.mem_toFinset.mpr hr
    have hwidth (r : ℕ) (hr : r ∈ A) : (exceptionalWidthScale : ℝ) * D.mass r ≤
        (exceptionalLabelWidth 17 1 L A r : ℝ) :=
      exceptional_mass_le_label_width D hP hu hH ha (by decide) (by decide) hbudget hLf hb' hAf (hAf r hr)
    have hz : D.mass 0 ≤ (921 / 3080 - 27 / 1000 : ℝ) :=
      D.zero_mass.trans (sub_le_sub_left (le_min ha (by norm_num)) _)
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

end Erdos361.A15
