module

public import Erdos361.Certificates.Row3Doubled.Checker
import all Erdos361.Certificates.Row3Doubled.Sound
import Erdos361.Certificates.Row3Doubled.Supports

/-! # Strict width checks for the doubled pair at orders nine and seventeen

Price each remaining label against the chosen labels. Stop once this
upper bound is strictly below the target. At the leaves, the listed
repairs also give a strict saving.
-/

@[expose] public section

open scoped List

namespace Erdos361.Certificates.Row3Doubled

/-- A zero-label charge or a paired charge saves strictly against the benchmark. -/
def strictRepairOK (e b : ℕ) (T E : List ℕ) (r s : ℕ) : Bool :=
  if s = 0 then
    E.contains r && (3 * r) % e == b && decide (unitW < 3 * floorU e b T r + cutU) &&
      decide ((cutU - minU) + minU / 3 +
        ((E.filter fun x => x != r).map (labelWidth e b T E)).sum < e * capU)
  else
    E.contains r && E.contains s && r != s && tailHit e b T (r + s) &&
      decide ((cutU - minU) + pairU +
        ((E.filter fun x => x != r && x != s).map (labelWidth e b T E)).sum < e * capU)

private def strictContinuations (e b : ℕ) (T : List ℕ) (repairs : List (List ℕ × List ℕ × ℕ × ℕ)) :
    List ℕ → List ℕ → Bool
  | chosen, [] => decide (widthTotal e b T chosen < e * capU) ||
      repairs.any fun q => q.1 == T && q.2.1 == chosen &&
        strictRepairOK e b T chosen q.2.2.1 q.2.2.2
  | chosen, r :: rs =>
    if decide (optimisticWidth e b T chosen (r :: rs) < e * capU) then true
    else strictContinuations e b T repairs chosen rs &&
      strictContinuations e b T repairs (chosen ++ [r]) rs

private def strictTargetOK (e b : ℕ) (repairs : List (List ℕ × List ℕ × ℕ × ℕ)) : Bool :=
  ((tailCandidates e).filter (tailValid e b)).all fun T =>
    strictContinuations e b T repairs [] (allowed e b T)

private theorem strict_continuations_sound {e b : ℕ} {T : List ℕ}
    {repairs : List (List ℕ × List ℕ × ℕ × ℕ)} {chosen extra pending : List ℕ}
    (hcheck : strictContinuations e b T repairs chosen pending = true) (hsub : extra <+ pending) :
    widthTotal e b T (chosen ++ extra) < e * capU ∨
      ∃ r s, strictRepairOK e b T (chosen ++ extra) r s = true := by
  induction pending generalizing chosen extra with
  | nil =>
    have hx := List.eq_nil_of_sublist_nil hsub
    subst extra
    simp only [List.append_nil]
    simp only [strictContinuations, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true] at hcheck
    rcases hcheck with h | ⟨q, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, _, h⟩
  | cons r rs ih =>
    by_cases hfit : optimisticWidth e b T chosen (r :: rs) < e * capU
    · exact Or.inl ((width_le_optimistic hsub).trans_lt hfit)
    · have hf : decide (optimisticWidth e b T chosen (r :: rs) < e * capU) = false :=
        decide_eq_false hfit
      simp only [strictContinuations, hf, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hcheck
      rcases List.sublist_cons_iff.mp hsub with hskip | ⟨rest, rfl, hr⟩
      · exact ih hcheck.1 hskip
      · simpa only [List.append_assoc, List.singleton_append] using ih hcheck.2 hr

/-- A checked target bounds the width of every valid tail `T ⊆ {0, …, e - 1}` and every set
`E` of occupied labels outside the reflection of the tail, or lists a repair of them. -/
private theorem strict_support_lt {e b : ℕ} {T E : List ℕ}
    {repairs : List (List ℕ × List ℕ × ℕ × ℕ)}
    (hcheck : strictTargetOK e b repairs = true) (hT : T <+ List.range e)
    (hvalid : tailValid e b T = true) (hE : E <+ allowed e b T) :
    widthTotal e b T E < e * capU ∨ ∃ r s, strictRepairOK e b T E r s = true := by
  have hv := hvalid
  simp only [tailValid, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hv
  have hzero : 0 ∈ T := hv.1.1
  have hrank := hv.1.2
  have hrange : List.range e = 0 :: List.range' 1 (e - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    simp only [List.range_eq_range', List.range'_succ, Nat.zero_add, Nat.succ_sub_one]
  have hcandidates : T ∈ tailCandidates e := by
    rw [hrange] at hT
    rcases List.sublist_cons_iff.mp hT with hskip | ⟨rest, rfl, hsub⟩
    · have h := (List.mem_range'_1.mp (hskip.subset hzero)).1
      omega
    · have hlen : rest.length = (e - 3) / 2 := by simp only [List.length_cons] at hrank; omega
      exact List.mem_map.mpr ⟨rest, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, rfl⟩
  have hmem := List.mem_filter.mpr ⟨hcandidates, hvalid⟩
  unfold strictTargetOK at hcheck
  simpa only [List.nil_append] using
    strict_continuations_sound (List.all_eq_true.mp hcheck T hmem) hE

set_option maxRecDepth 64000 in
private theorem strict_target9_3 : strictTargetOK 9 3 repairs9_3 = true := by decide +kernel

set_option maxRecDepth 64000 in
private theorem strict_target9_6 : strictTargetOK 9 6 repairs9_6 = true := by decide +kernel

set_option maxRecDepth 64000 in
private theorem strict_target17_1 : strictTargetOK 17 1 repairs17_1 = true := by decide +kernel

/-- **The supports of the doubled pair.** At the targets `(e, b) = (9, 3), (9, 6), (17, 1)`,
every valid tail `T ⊆ {0, …, e - 1}` and every set `E` of occupied labels outside its reflection
fall strictly below `e μ` by their widths, or pass a repair. -/
theorem strict_support_cap {e b : ℕ} (heb : (e, b) = (9, 3) ∨ (e, b) = (9, 6) ∨ (e, b) = (17, 1))
    {T E : List ℕ} (hT : T <+ List.range e) (hvalid : tailValid e b T = true)
    (hE : E <+ allowed e b T) :
    widthTotal e b T E < e * capU ∨ ∃ r s, strictRepairOK e b T E r s = true := by
  simp only [Prod.mk.injEq] at heb
  rcases heb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact strict_support_lt strict_target9_3 hT hvalid hE
  · exact strict_support_lt strict_target9_6 hT hvalid hE
  · exact strict_support_lt strict_target17_1 hT hvalid hE

end Erdos361.Certificates.Row3Doubled
