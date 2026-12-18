module

public import Erdos361.Certificates.T6TripledWidths.Data
public import Erdos361.Certificates.T6TripledWidths.Sound

/-! # Applying the checked repair table -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- Any case selected from the checked table forces a score below the benchmark under
its physical width inequalities. -/
theorem score_lt_of_mem {b : Core × List Case} (hb : b ∈ batches) {a : Case}
    (ha : a ∈ b.2) {m : ℕ → ℝ} (hm : WidthRows b.1 a m) :
    (a.columns.map m).sum / b.1.denominator / b.1.order < 3 / 56 := by
  have hbatch := List.all_eq_true.mp batches_ok b hb
  exact case_sound (List.all_eq_true.mp hbatch a ha) hm

/-- Any proper subsequence of a checked eligible list forces the same bound using only
its individual physical caps. -/
theorem score_lt_of_proper_mem {b : Core × ProperCover} (hb : b ∈ properBatches)
    {labels : List ℕ} (hsub : labels.Sublist b.2.labels) (hshort : labels.length < b.2.labels.length)
    {m : ℕ → ℝ} (hm : ∀ i ∈ 0 :: labels, m i ≤ (b.1.cap i : ℝ)) :
    ((0 :: labels).map m).sum / b.1.denominator / b.1.order < 3 / 56 :=
  proper_sound (List.all_eq_true.mp proper_batches_ok b hb) hsub hshort hm

end Erdos361.Certificates.T6TripledWidths
