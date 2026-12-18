module

public import Erdos361.UpperBound.Anchors.A15.DoubledExceptionalChecker
import Mathlib.Data.List.Sublists

/-! # Pruning the exceptional doubled support census -/

@[expose] public section

open scoped List

namespace Erdos361.A15

/-- The width sum obtained by pricing every pending label against the labels
already selected. Adding labels can only reduce each existing price. -/
def exceptionalOptimisticWidth (e b : ℕ) (T chosen pending : List ℕ) : ℕ :=
  Nat.add (exceptionalWidthTotal e b T chosen) (pending.map (exceptionalLabelWidth e b T chosen)).sum

/-- Check all continuations of a list of chosen labels, stopping when the
optimistic width already fits the budget. -/
def checkExceptionalContinuations (e b : ℕ) (T : List ℕ) (alternative : List ℕ → List ℕ → Bool) :
    List ℕ → List ℕ → Bool
  | chosen, [] => alternative T chosen || Nat.ble (exceptionalWidthTotal e b T chosen) (Nat.mul e exceptionalCapUnits)
  | chosen, r :: rs =>
    if Nat.ble (exceptionalOptimisticWidth e b T chosen (r :: rs)) (Nat.mul e exceptionalCapUnits) then true
    else checkExceptionalContinuations e b T alternative chosen rs &&
      checkExceptionalContinuations e b T alternative (chosen ++ [r]) rs

private theorem labelWidth_antitone {e b r : ℕ} {T A B : List ℕ} (hAB : A ⊆ B) :
    exceptionalLabelWidth e b T B r ≤ exceptionalLabelWidth e b T A r := by
  unfold exceptionalLabelWidth
  by_cases hA : A.any (fun s => exceptionalTailHit e b T (Nat.add r s)) = true
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hA
    have hB : B.any (fun s => exceptionalTailHit e b T (Nat.add r s)) = true :=
      List.any_eq_true.mpr ⟨s, hAB hs, h⟩
    simp only [ite_eq_left hA, ite_eq_left hB, le_refl]
  · by_cases hB : B.any (fun s => exceptionalTailHit e b T (Nat.add r s)) = true
    · simp only [ite_eq_right hA, ite_eq_left hB, min_le_left]
    · simp only [ite_eq_right hA, ite_eq_right hB, le_refl]

private theorem list_sum_map_mono {l : List ℕ} {f g : ℕ → ℕ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun a ha => h a (by simp [ha]))

private theorem list_sum_map_sublist {xs ys : List ℕ} (h : xs <+ ys) (f : ℕ → ℕ) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction h with
  | slnil => simp
  | cons a h ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a h ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem width_le_optimistic {e b : ℕ} {T chosen extra pending : List ℕ}
    (hsub : extra <+ pending) :
    exceptionalWidthTotal e b T (chosen ++ extra) ≤ exceptionalOptimisticWidth e b T chosen pending := by
  have hmono (r : ℕ) : exceptionalLabelWidth e b T (chosen ++ extra) r ≤
      exceptionalLabelWidth e b T chosen r := labelWidth_antitone fun _ h => List.mem_append_left _ h
  unfold exceptionalWidthTotal exceptionalOptimisticWidth
  simp only [exceptionalWidthTotal, Nat.add_eq, List.map_append, List.sum_append]
  have ha := list_sum_map_mono (l := chosen) fun r _ => hmono r
  have hb := list_sum_map_mono (l := extra) fun r _ => hmono r
  have hc := list_sum_map_sublist hsub (exceptionalLabelWidth e b T chosen)
  omega

private theorem checked_continuation_sound {e b : ℕ} {T : List ℕ}
    {alternative : List ℕ → List ℕ → Bool} {chosen extra pending : List ℕ}
    (hcheck : checkExceptionalContinuations e b T alternative chosen pending = true)
    (hsub : extra <+ pending) :
    exceptionalWidthTotal e b T (chosen ++ extra) ≤ e * exceptionalCapUnits ∨
      alternative T (chosen ++ extra) = true := by
  induction pending generalizing chosen extra with
  | nil =>
    have hx := List.eq_nil_of_sublist_nil hsub
    subst extra
    simp only [List.append_nil]
    simp only [checkExceptionalContinuations, Bool.or_eq_true, Nat.ble_eq, Nat.mul_eq] at hcheck
    exact hcheck.symm
  | cons r rs ih =>
    by_cases hfit : Nat.ble (exceptionalOptimisticWidth e b T chosen (r :: rs)) (Nat.mul e exceptionalCapUnits) = true
    · exact Or.inl ((width_le_optimistic hsub).trans (Nat.ble_eq.mp hfit))
    · simp only [checkExceptionalContinuations, ite_eq_right hfit, Bool.and_eq_true] at hcheck
      rcases List.sublist_cons_iff.mp hsub with hskip | ⟨rest, rfl, hr⟩
      · exact ih hcheck.1 hskip
      · simpa only [List.append_assoc, List.singleton_append] using ih hcheck.2 hr

/-- Extract the checked bound or its alternative for a single fixed tail. -/
theorem exceptional_width_budget_or_tail_alternative {e b : ℕ} {T E : List ℕ}
    {alternative : List ℕ → List ℕ → Bool}
    (hcheck : checkExceptionalContinuations e b T alternative [] (exceptionalAllowed e b T) = true)
    (hE : E <+ exceptionalAllowed e b T) :
    exceptionalWidthTotal e b T E ≤ e * exceptionalCapUnits ∨ alternative T E = true :=
  checked_continuation_sound hcheck hE

/-- Generate only tails of the saturated size that contain zero. -/
def exceptionalSaturatedTailCandidates (e : ℕ) : List (List ℕ) :=
  (List.sublistsLen ((e - 3) / 2) (List.range' 1 (e - 1))).map (0 :: ·)

/-- Check every saturated tail and its possible physical prefix supports. -/
def checkPrunedExceptionalDoubledTargetWith (e b : ℕ) (alternative : List ℕ → List ℕ → Bool) : Bool :=
  ((exceptionalSaturatedTailCandidates e).filter (exceptionalTailValid e b)).all fun T =>
    checkExceptionalContinuations e b T alternative [] (exceptionalAllowed e b T)

/-- Every actual support occurs in the pruned census or is covered by a
verified optimistic bound. -/
theorem exceptional_width_budget_or_pruned_alternative {e b : ℕ} {T E : List ℕ}
    {alternative : List ℕ → List ℕ → Bool}
    (hcheck : checkPrunedExceptionalDoubledTargetWith e b alternative = true) (hT : T <+ List.range e)
    (hvalid : exceptionalTailValid e b T = true) (hE : E <+ exceptionalAllowed e b T) :
    exceptionalWidthTotal e b T E ≤ e * exceptionalCapUnits ∨ alternative T E = true := by
  have hv := hvalid
  simp only [exceptionalTailValid, Bool.and_eq_true, Nat.beq_eq, Nat.mul_eq, Nat.add_eq] at hv
  have hzero : 0 ∈ T := List.contains_iff_mem.mp hv.1.1
  have hrank := hv.1.2
  have hrange : List.range e = 0 :: List.range' 1 (e - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    simp only [List.range_eq_range', List.range'_succ, Nat.zero_add, Nat.succ_sub_one]
  have hcandidates : T ∈ exceptionalSaturatedTailCandidates e := by
    rw [hrange] at hT
    rcases List.sublist_cons_iff.mp hT with hskip | ⟨rest, rfl, hsub⟩
    · have h := (List.mem_range'_1.mp (hskip.subset hzero)).1
      omega
    · have hlen : rest.length = (e - 3) / 2 := by simp only [List.length_cons] at hrank; omega
      exact List.mem_map.mpr ⟨rest, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, rfl⟩
  have hmem := List.mem_filter.mpr ⟨hcandidates, hvalid⟩
  unfold checkPrunedExceptionalDoubledTargetWith at hcheck
  exact checked_continuation_sound (List.all_eq_true.mp hcheck T hmem) hE

end Erdos361.A15
