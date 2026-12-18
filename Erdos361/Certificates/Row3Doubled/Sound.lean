module

public import Erdos361.Certificates.Row3Doubled.Checker
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The doubled pair of ranges B and C of row 3: soundness

The census: every admissible odd order below `251` other than `9` and `17` is a census order;
a positive count of copies of a rank reaches every quotient rank; the width scan is the sum of
the rank widths; so a checked order bounds every cardinality other than the mixed cases
(`census_le`). The supports: the pruned search reaches every set of occupied labels of a valid
tail, or proves its optimistic width, which bounds the width of every continuation; so a
checked target bounds the width of every tail and set of occupied labels, or lists a repair
that passes `repairOK` (`support_le`). -/

@[expose] public section

open scoped List

namespace Erdos361.Certificates.Row3Doubled

/-! ## The census -/

/-- Every admissible odd order below `251` other than `9` and `17` is a census order. -/
theorem mem_censusOrders {e : ℕ} (he₉ : 9 ≤ e) (he : e < 251) (hodd : Odd e)
    (hdvd : ¬ e ∣ 60060) (hsupp : e ∉ supportOrders) : e ∈ censusOrders := by
  have hn : 60060 % e ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
  simp [censusOrders, he₉, he, Nat.odd_iff.mp hodd, hn, hsupp]

/-- Every stored count of copies is at most `23`. -/
theorem reps_le (e j : ℕ) : reps e j ≤ 23 := by
  unfold reps repsUsing
  cases h : (List.range' 1 23).find? (fun h => repTest e j h (divisorsOf e)) with
  | none => simp
  | some k =>
    have hk := List.mem_range'_1.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    omega

private theorem divisorsOf_mem {e d : ℕ} (he : 0 < e) (hd : d ∣ e) (hodd : Odd d)
    (hq : ¬ d ∣ 60060) : d ∈ divisorsOf e := by
  have h₉ : 9 ≤ d := by
    by_contra! h
    interval_cases d <;> first | exact hq (by decide) | norm_num [Nat.odd_iff] at hodd
  have hle := Nat.le_of_dvd he hd
  have hR : d < 9 + (e - 8) := by omega
  have hne : 60060 % d ≠ 0 := fun h => hq (Nat.dvd_of_mod_eq_zero h)
  simp [divisorsOf, h₉, hR, Nat.mod_eq_zero_of_dvd hd, hne]

/-- A positive stored count of copies of a rank reaches the rank of every admissible
divisor. -/
theorem reps_hit {e j d : ℕ} (he : Odd e) (hd : d ∣ e) (hq : ¬ d ∣ 60060) (hpos : 0 < reps e j) :
    rankAt e d ≤ reps e j * (j * d / e) := by
  have hdodd : Odd d := by
    obtain ⟨q, hq⟩ := hd
    rw [hq] at he
    exact Nat.Odd.of_mul_left he
  have he₀ : 0 < e := by obtain ⟨m, hm⟩ := he; omega
  unfold reps repsUsing at hpos ⊢
  cases h : (List.range' 1 23).find? (fun h => repTest e j h (divisorsOf e)) with
  | none => simp [h] at hpos
  | some k =>
    have hh := (List.find?_eq_some_iff_append.mp h).1
    have hcheck := List.all_eq_true.mp hh d (divisorsOf_mem he₀ hd hdodd hq)
    exact of_decide_eq_true hcheck

private theorem foldl_add_sum (xs : List ℕ) (a : ℕ) : xs.foldl (· + ·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]

private theorem accumulate_eq_scanl (xs : List ℕ) (a : ℕ) :
    accumulate a xs = xs.scanl (· + ·) a := by
  induction xs generalizing a <;> simp [accumulate, List.scanl_cons, *]

private theorem widthScan_getD {e r : ℕ} (hr : r ≤ (e - 1) / 2) :
    (widthScan e).getD r 0 = widthU 0 + ∑ j ∈ Finset.Icc 1 r, widthU (reps e j) := by
  let L := (List.range' 1 ((e - 1) / 2)).map fun j => widthU (reps e j)
  have hscan : widthScan e = L.scanl (· + ·) (widthU 0) := by
    simp only [widthScan, accumulate_eq_scanl, L, reps]
  have hi : r < (L.scanl (· + ·) (widthU 0)).length := by
    simpa [L] using Nat.lt_succ_of_le hr
  rw [hscan, List.getD_eq_getElem _ _ hi, List.getElem_scanl]
  unfold L
  rw [← List.map_take, List.take_range'_of_length_ge hr, foldl_add_sum,
    ← List.sum_toFinset _ (List.nodup_range' (step := 1)), List.toFinset_range'_1_1]

/-- A checked order bounds every cardinality `m` other than the mixed cases: the first
`r = min(m, (e - 1)/2 - m)` ranks by their repeated floors and the others paired. -/
theorem census_le {e m : ℕ} (hcheck : orderOK e = true) (hm : m ≤ (e - 1) / 2)
    (hmix : (e, m) ∉ mixedCases) :
    widthU 0 + ∑ j ∈ Finset.Icc 1 (min m ((e - 1) / 2 - m)), widthU (reps e j) +
      (m - min m ((e - 1) / 2 - m)) * widthU 2 ≤ e * capU := by
  have h := List.all_eq_true.mp hcheck m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  rw [← widthScan_getD ((min_le_left _ _).trans hm)]
  exact h.resolve_left hmix

/-! ## The supports -/

private theorem labelWidth_antitone {e b r : ℕ} {T A B : List ℕ} (hAB : A ⊆ B) :
    labelWidth e b T B r ≤ labelWidth e b T A r := by
  unfold labelWidth
  by_cases hA : A.any (fun s => tailHit e b T (r + s)) = true
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hA
    have hB : B.any (fun s => tailHit e b T (r + s)) = true :=
      List.any_eq_true.mpr ⟨s, hAB hs, h⟩
    simp only [ite_eq_left hA, ite_eq_left hB, le_refl]
  · by_cases hB : B.any (fun s => tailHit e b T (r + s)) = true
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
    widthTotal e b T (chosen ++ extra) ≤ optimisticWidth e b T chosen pending := by
  have hmono (r : ℕ) : labelWidth e b T (chosen ++ extra) r ≤ labelWidth e b T chosen r :=
    labelWidth_antitone fun _ h => List.mem_append_left _ h
  unfold widthTotal optimisticWidth
  simp only [widthTotal, List.map_append, List.sum_append]
  have ha := list_sum_map_mono (l := chosen) fun r _ => hmono r
  have hb := list_sum_map_mono (l := extra) fun r _ => hmono r
  have hc := list_sum_map_sublist hsub (labelWidth e b T chosen)
  omega

private theorem continuations_sound {e b : ℕ} {T : List ℕ}
    {repairs : List (List ℕ × List ℕ × ℕ × ℕ)} {chosen extra pending : List ℕ}
    (hcheck : continuations e b T repairs chosen pending = true) (hsub : extra <+ pending) :
    widthTotal e b T (chosen ++ extra) ≤ e * capU ∨
      ∃ r s, repairOK e b T (chosen ++ extra) r s = true := by
  induction pending generalizing chosen extra with
  | nil =>
    have hx := List.eq_nil_of_sublist_nil hsub
    subst extra
    simp only [List.append_nil]
    simp only [continuations, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true] at hcheck
    rcases hcheck with h | ⟨q, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, _, h⟩
  | cons r rs ih =>
    by_cases hfit : optimisticWidth e b T chosen (r :: rs) ≤ e * capU
    · exact Or.inl ((width_le_optimistic hsub).trans hfit)
    · have hf : decide (optimisticWidth e b T chosen (r :: rs) ≤ e * capU) = false :=
        decide_eq_false hfit
      simp only [continuations, hf, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hcheck
      rcases List.sublist_cons_iff.mp hsub with hskip | ⟨rest, rfl, hr⟩
      · exact ih hcheck.1 hskip
      · simpa only [List.append_assoc, List.singleton_append] using ih hcheck.2 hr

/-- A checked target bounds the width of every valid tail `T ⊆ {0, …, e - 1}` and every set
`E` of occupied labels outside the reflection of the tail, or lists a repair of them. -/
theorem support_le {e b : ℕ} {T E : List ℕ} {repairs : List (List ℕ × List ℕ × ℕ × ℕ)}
    (hcheck : targetOK e b repairs = true) (hT : T <+ List.range e)
    (hvalid : tailValid e b T = true) (hE : E <+ allowed e b T) :
    widthTotal e b T E ≤ e * capU ∨ ∃ r s, repairOK e b T E r s = true := by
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
  unfold targetOK at hcheck
  simpa only [List.nil_append] using continuations_sound (List.all_eq_true.mp hcheck T hmem) hE

end Erdos361.Certificates.Row3Doubled
