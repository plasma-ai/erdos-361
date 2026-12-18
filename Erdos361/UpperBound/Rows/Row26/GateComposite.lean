module

public import Erdos361.UpperBound.Rows.Row26.GateOrdinary
public import Erdos361.Certificates.Row26Doubled.Composite
import Erdos361.Certificates.Row26Doubled.CompositeData
import Erdos361.Certificates.Dual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Row 26: composite quotients in the moving doubled gate

At the composite orders `25, 27, 45` the width sum through `7/23` is bounded by a dual
certificate of rank words for each number of occupied ranks
(`Erdos361/Certificates/Row26Doubled/Composite.lean`). Writing `x_j = 7/23 - f_j ≥ 0` for the
first heights `f_j`, every certified word `w` gives `∑_{j ∈ w} x_j ≤ |w| · 7/23 - ℓ`, and the
minimum gives `x_j ≤ 7/23 - 133/5720`; a weighted sum covering every rank bounds `∑ x_j`.
-/

@[expose] public section

namespace Erdos361.Row26

open A15 Certificates Certificates.Row26Doubled

private theorem sum_count_mul {s : Finset ℕ} {w : List ℕ} (hw : ∀ r ∈ w, r ∈ s) (x : ℕ → ℝ) :
    ∑ j ∈ s, (w.count j : ℝ) * x j = (w.map x).sum := by
  classical
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  refine (Finset.sum_subset (fun r hr => hw r (List.mem_toFinset.mp hr)) fun r _ hr => ?_).symm
  rw [List.count_eq_zero_of_not_mem (fun h => hr (List.mem_toFinset.mpr h)), Nat.cast_zero,
    zero_mul]

private theorem sum_map_cutoff_sub (l : List ℕ) (f : ℕ → ℝ) :
    (l.map fun j => 7 / 23 - f j).sum = l.length * (7 / 23) - (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.cast_succ]
    ring

private theorem wordLoad_cast (words : List (List ℕ × ℕ)) (j : ℕ) :
    (wordLoad words j : ℝ) = (words.map fun p => (p.2 : ℝ) * (p.1.count j : ℝ)).sum := by
  simp only [wordLoad, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul]

/-- A checked dual certificate bounds the width sum through `7/23` by `e · 3/55`. -/
theorem width_le_of_checkComposite {e m D : ℕ} {words : List (List ℕ × ℕ)}
    (hcheck : checkComposite e m D words = true) (he : 0 < e) {first : ℕ → ℝ}
    (hmin : ∀ j ∈ Finset.Icc 1 m, (133 / 5720 : ℝ) ≤ first j)
    (hmax : ∀ j ∈ Finset.Icc 1 m, first j ≤ 7 / 23) (hword : MixedRankCosts e m first) :
    (7 / 23 - 133 / 5720 : ℝ) + ∑ j ∈ Finset.Icc 1 m, (7 / 23 - first j) ≤
      (e : ℝ) * (3 / 55) := by
  classical
  obtain ⟨hD, hwords, hbound⟩ := composite_of_check hcheck
  let x (j : ℕ) : ℝ := 7 / 23 - first j
  have hrow (p : List ℕ × ℕ) (hp : p ∈ words) :
      (p.1.map x).sum ≤ p.1.length * (7 / 23) - 2993 / 5720 := by
    obtain ⟨hr, -, hd⟩ := hwords p hp
    have hcost := hword (fun i : Fin p.1.length => p.1[i.1])
      (fun i => Finset.mem_Icc.mpr (hr _ (List.getElem_mem _)))
      (fun d hd₁ hdv h4620 => by
        have hsum := Fin.sum_univ_fun_getElem p.1 (fun r => r * d / e)
        rw [hsum]
        exact hd d (divisors_mem he hd₁ hdv h4620))
    rw [Fin.sum_univ_fun_getElem] at hcost
    have hsub : (p.1.map x).sum = p.1.length * (7 / 23) - (p.1.map first).sum :=
      sum_map_cutoff_sub p.1 first
    linarith only [hsub, hcost]
  have hinside (p : List ℕ × ℕ) (hp : p ∈ words) : ∀ r ∈ p.1, r ∈ Finset.Icc 1 m :=
    fun r hr => Finset.mem_Icc.mpr ((hwords p hp).1 r hr)
  -- The covering inequality `D ∑ x ≤ ∑_w y_w ∑_{j ∈ w} x_j + ∑_j (D - load_j) x_j`.
  have hcover : (D : ℝ) * ∑ j ∈ Finset.Icc 1 m, x j ≤
      (words.map fun p => (p.2 : ℝ) * (p.1.map x).sum).sum +
        ∑ j ∈ Finset.Icc 1 m, ((D - wordLoad words j : ℕ) : ℝ) * x j := by
    have hload := sum_load_mul_finset words (Finset.Icc 1 m) (fun p => (p.2 : ℝ))
      (fun p t => (p.1.count t : ℝ)) x
    beta_reduce at hload
    have hwords' : (words.map fun p => (p.2 : ℝ) * ∑ t ∈ Finset.Icc 1 m, (p.1.count t : ℝ) * x t) =
        words.map fun p => (p.2 : ℝ) * (p.1.map x).sum :=
      List.map_congr_left fun p hp => by rw [sum_count_mul (hinside p hp)]
    rw [← hwords', ← hload, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← wordLoad_cast, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by simp only [x]; linarith only [hmax j hj])
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  have hwordsum : (words.map fun p => (p.2 : ℝ) * (p.1.map x).sum).sum ≤
      (words.map fun p => (p.2 : ℝ) * (p.1.length * (7 / 23) - 2993 / 5720)).sum :=
    List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hrow p hp) (Nat.cast_nonneg _)
  have hunits : ∑ j ∈ Finset.Icc 1 m, ((D - wordLoad words j : ℕ) : ℝ) * x j ≤
      (∑ j ∈ Finset.Icc 1 m, ((D - wordLoad words j : ℕ) : ℝ)) * (7 / 23 - 133 / 5720) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (by simp only [x]; linarith only [hmin j hj]) (Nat.cast_nonneg _)
  -- The checked integer bound in units of `1/Q`.
  have hR := (Nat.cast_le (α := ℝ)).mpr hbound
  simp only [Nat.cast_add, Nat.cast_mul] at hR
  rw [Nat.cast_sub (by decide +kernel : minimumUnits ≤ cutoffUnits), cutoffUnits_cast,
    minimumUnits_cast, capUnits_cast] at hR
  have hW : ((words.map fun p => p.2 * (p.1.length * cutoffUnits - budgetUnits)).sum : ℝ) =
      unitScale * (words.map fun p => (p.2 : ℝ) * (p.1.length * (7 / 23) - 2993 / 5720)).sum := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    simp only [Function.comp_apply, Nat.cast_mul]
    rw [Nat.cast_sub (hwords p hp).2.1, Nat.cast_mul, cutoffUnits_cast, budgetUnits_cast]
    ring
  have hU : (((List.range' 1 m).map fun j => D - wordLoad words j).sum : ℝ) =
      ∑ j ∈ Finset.Icc 1 m, ((D - wordLoad words j : ℕ) : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map, ← List.toFinset_range'_1_1,
      List.sum_toFinset _ List.nodup_range']
    rfl
  rw [hW, hU] at hR
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hscaled : (D : ℝ) * (7 / 23 - 133 / 5720) +
      (words.map fun p => (p.2 : ℝ) * (p.1.length * (7 / 23) - 2993 / 5720)).sum +
      (∑ j ∈ Finset.Icc 1 m, ((D - wordLoad words j : ℕ) : ℝ)) * (7 / 23 - 133 / 5720) ≤
      D * (e * (3 / 55)) := by
    refine le_of_mul_le_mul_left ?_ unitScale_pos
    linear_combination hR
  have hfinal : (D : ℝ) * ((7 / 23 - 133 / 5720) + ∑ j ∈ Finset.Icc 1 m, x j) ≤
      (D : ℝ) * ((e : ℝ) * (3 / 55)) := by
    linear_combination hcover + hwordsum + hunits + hscaled
  exact le_of_mul_le_mul_left hfinal hD'

/-- **Composite orders.** The prefix through `7/23` is at most `3/55` at every contracted
doubled quotient of order `25`, `27` or `45`. -/
theorem composite_mixedRankWidthCap {e : ℕ} (he : e ∈ compositeOrders) :
    MixedRankWidthCap (7 / 23) (3 / 55) e := by
  intro hodd m first hm hmin hmax hword
  have hall : (List.range ((e - 1) / 2 + 1)).all (checkCompositeIn compositeCertificates e) =
      true := List.all_eq_true.mp composite_ok e he
  have hcheck := List.all_eq_true.mp hall m (List.mem_range.mpr (by omega))
  obtain ⟨D, words, hc⟩ := exists_composite_of_check hcheck
  have he₀ : 0 < e := by obtain ⟨k, hk⟩ := hodd; omega
  exact width_le_of_checkComposite hc he₀ hmin hmax hword

/-- **Composite orders.** The prefix cap through `7/23` at the composite orders. -/
theorem composite_tailCap {e : ℕ} (he : e ∈ compositeOrders) : TailCap (7 / 23) (3 / 55) e :=
  tailCap_of_mixedRankWidthCap (by norm_num) (by norm_num) (by norm_num)
    (composite_mixedRankWidthCap he)

end Erdos361.Row26
