module

public import Erdos361.UpperBound.Anchors.A15.DoubledPrimeSupport
public import Erdos361.UpperBound.Anchors.A15.DoubledNineteen.Part0
public import Erdos361.UpperBound.Anchors.A15.DoubledNineteen.Part64
public import Erdos361.UpperBound.Anchors.A15.DoubledNineteen.Part128
public import Erdos361.UpperBound.Anchors.A15.DoubledNineteen.Part192
import Erdos361.UpperBound.Anchors.A15.DoubledNineteen.Coverage

/-! # Order nineteen in the exceptional doubled gate -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.A15

/-- The four checked support batches cover the normalized order-nineteen census. -/
theorem checked_nineteen_doubled :
    nineteenDoubledTails.all checkNineteenDoubledTail = true := by
  have hend : (nineteenDoubledTails.drop (192 + 64)).all checkNineteenDoubledTail = true := by
    have hnil : nineteenDoubledTails.drop (192 + 64) = [] :=
      List.drop_eq_nil_of_le (by rw [nineteenDoubledTails_length])
    simp [hnil]
  have h := checked_nineteen_suffix checked_nineteen_batch_0
    (checked_nineteen_suffix checked_nineteen_batch_64
      (checked_nineteen_suffix checked_nineteen_batch_128 (checked_nineteen_suffix checked_nineteen_batch_192 hend)))
  simpa only [List.drop_zero] using h

/-- The raw physical order-nineteen cap follows from the pruned census. -/
theorem normalized_nineteen_doubled_tail_cap : NormalizedPrimeDoubledTailCap 19 := by
  intro U S P a H u E D hP hu hE hH ha hbudget T hT₀ hT hmiss htail hb
  refine profile_le_of_exceptional_doubled_tail_cases (b := 1) D hP hu (by decide) (by decide) hE
    hH ha hbudget T hT₀ hT (by simpa only [Nat.cast_one] using hmiss) htail
    (by simpa only [Nat.cast_one] using hb) ?_
  intro L A hLsub hLvalid hAsub _ _
  obtain ⟨M, hM, hp⟩ := nineteenDoubledTails_cover hLsub hLvalid
  have hcheck := List.all_eq_true.mp checked_nineteen_doubled M hM
  rw [exceptionalAllowed_tail_perm hp] at hAsub
  have h := exceptional_width_budget_or_tail_alternative (alternative := fun _ _ => false) hcheck hAsub
  rw [exceptionalWidthTotal_tail_perm hp]
  exact Or.inl (h.resolve_right Bool.false_ne_true)

end Erdos361.A15
