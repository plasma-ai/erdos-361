module

public import Erdos361.Certificates.Row0Missing13.Rows
public import Erdos361.Certificates.Row0Missing13.WidthChecker
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the missing-thirteen width checker -/

@[expose] public section

namespace Erdos361.Certificates.Row0Missing13

namespace WidthKernel

/-- The kernel membership test is list membership. -/
private theorem mem_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    mem x xs = true ↔ x ∈ xs := by
  simp only [mem, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun h => ⟨x, h, rfl⟩

/-- The kernel count is `List.count`. -/
private theorem count_eq {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    count x xs = xs.count x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y
    · subst h
      simp [count, ih]
    · simp [count, h, ih, Ne.symm h]

/-- The kernel sum is `List.sum`. -/
private theorem sum_eq (xs : List ℕ) : sum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sum, ih, Nat.add_eq]

/-- The signed multiplicity of a variable in a row. -/
private def coeff (e : ℕ) (support : List ℕ) (row : Row) (v : Variable) : ℝ :=
  (count v (positive row) : ℝ) - count v (negative e support row)

/-- The value of a row's left side under an assignment of the variables. -/
private def rowValue (e : ℕ) (support : List ℕ) (m : Variable → ℝ) (row : Row) : ℝ :=
  ((positive row).map m).sum - ((negative e support row).map m).sum

/-- A row mentions only checked variables and holds under the assignment. -/
private def RowFits (e : ℕ) (support : List ℕ) (m : Variable → ℝ) (row : Row) : Prop :=
  (∀ v ∈ positive row, v ∈ vars support) ∧
  (∀ v ∈ negative e support row, v ∈ vars support) ∧
  rowValue e support m row ≤ (rhs row : ℝ) / 7500

/-- A list sum over variables in a finset is a weighted finset sum. -/
private theorem sum_map_eq_sum_count {xs : List Variable} {S : Finset Variable}
    (hx : ∀ v ∈ xs, v ∈ S) (m : Variable → ℝ) :
    (xs.map m).sum = ∑ v ∈ S, (count v xs : ℝ) * m v := by
  rw [Finset.sum_list_map_count xs m]
  simp only [nsmul_eq_mul, count_eq]
  refine Finset.sum_subset (fun v hv => hx v (List.mem_toFinset.mp hv)) fun v _ hv => ?_
  rw [List.count_eq_zero_of_not_mem (by simpa using hv), Nat.cast_zero, zero_mul]

/-- A fitting row is a linear inequality in the checked variables. -/
private theorem RowFits.linear {e : ℕ} {support : List ℕ} {m : Variable → ℝ} {row : Row}
    (h : RowFits e support m row) :
    ∑ v ∈ (vars support).toFinset, coeff e support row v * m v ≤ (rhs row : ℝ) / 7500 := by
  have hp := sum_map_eq_sum_count (fun v hv => List.mem_toFinset.mpr (h.1 v hv)) m
  have hn := sum_map_eq_sum_count (fun v hv => List.mem_toFinset.mpr (h.2.1 v hv)) m
  have hv := h.2.2
  rw [rowValue, hp, hn] at hv
  simpa only [coeff, sub_mul, Finset.sum_sub_distrib] using hv

/-- The cast kernel load is a list sum of weighted counts. -/
private theorem cast_load (terms : Row → List Variable) (v : Variable) (rows : List (ℕ × Row)) :
    (load terms v rows : ℝ) = (rows.map fun p => (p.1 : ℝ) * count v (terms p.2)).sum := by
  induction rows with
  | nil => simp [load]
  | cons p rows ih =>
    rcases p with ⟨n, row⟩
    simp [load, ih, Nat.add_eq, Nat.mul_eq]

/-- The cast kernel cost is a list sum of weighted bounds. -/
private theorem cast_cost (rows : List (ℕ × Row)) :
    (cost rows : ℝ) = (rows.map fun p => (p.1 : ℝ) * rhs p.2).sum := by
  induction rows with
  | nil => simp [cost]
  | cons p rows ih =>
    rcases p with ⟨n, row⟩
    simp [cost, ih, Nat.add_eq, Nat.mul_eq]

/-- The scaled multipliers give the signed load of a variable. -/
private theorem weighted_load (e : ℕ) (support : List ℕ) (v : Variable) (scale : ℕ)
    (rows : List (ℕ × Row)) :
    (rows.map fun p => ((p.1 : ℝ) / scale) * coeff e support p.2 v).sum =
      ((load positive v rows : ℝ) - load (negative e support) v rows) / scale := by
  rw [cast_load, cast_load]
  induction rows with
  | nil => simp
  | cons p rows ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [coeff]
    ring

/-- The scaled multipliers give the scaled cost. -/
private theorem weighted_cost (scale : ℕ) (rows : List (ℕ × Row)) :
    (rows.map fun p => ((p.1 : ℝ) / scale) * ((rhs p.2 : ℝ) / 7500)).sum =
      (cost rows : ℝ) / (scale * 7500) := by
  rw [cast_cost]
  induction rows with
  | nil => simp
  | cons p rows ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- A checked dual bounds the sum of a nonnegative assignment satisfying its rows. -/
private theorem dualOK_sound {e : ℕ} {support : List ℕ} {path : List Row} {scale : ℕ}
    {rows : List (ℕ × Row)} {m : Variable → ℝ} (hm : ∀ v, 0 ≤ m v)
    (ha : ∀ row, available support path row = true → RowFits e support m row)
    (hc : dualOK e support path scale rows = true) :
    ∑ v ∈ (vars support).toFinset, m v ≤ (e : ℝ) / 30 + 1720 / 7500 := by
  simp only [dualOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Nat.add_eq, Nat.mul_eq] at hc
  obtain ⟨⟨⟨hs, hrows⟩, hload⟩, hcost⟩ := hc
  have hs' : (0 : ℝ) < scale := by exact_mod_cast hs
  calc
    _ ≤ (rows.map fun p => ((p.1 : ℝ) / scale) * ((rhs p.2 : ℝ) / 7500)).sum := by
      apply sum_le_of_dual_finset (coeff := fun p => coeff e support p.2)
      · exact fun v _ => hm v
      · exact fun p _ => div_nonneg (Nat.cast_nonneg p.1) hs'.le
      · exact fun p hp => (ha p.2 (hrows p hp).2).linear
      · intro v hv
        rw [weighted_load, le_div_iff₀ hs']
        have h := hload v (List.mem_toFinset.mp hv)
        have h' : (scale : ℝ) + load (negative e support) v rows ≤ load positive v rows := by
          exact_mod_cast h
        linarith
    _ ≤ _ := by
      rw [weighted_cost, div_le_iff₀ (by positivity : (0 : ℝ) < scale * 7500)]
      have h' : (cost rows : ℝ) ≤ scale * (250 * (e : ℝ) + 1720) := by exact_mod_cast hcost
      convert h' using 1
      ring

variable {e b : ℕ} {A : Finset (ZMod e)} {support : List ℕ} {a : ℝ} {w : ZMod e → ℝ}

/-- The assignment of widths, offset and slack. -/
private noncomputable def mass (a : ℝ) (w : ZMod e → ℝ) : Variable → ℝ
  | .width r => w r
  | .offset => a - minimum
  | .slack => cutoff - a

/-- A label below the order is in the support exactly when its residue is. -/
private theorem cast_mem_iff (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e))
    (hr : ∀ r ∈ support, r < e) {x : ℕ} (hx : x < e) : (x : ZMod e) ∈ A ↔ x ∈ support := by
  rw [hA, Finset.mem_image]
  constructor
  · rintro ⟨r, h, h'⟩
    have hm := List.mem_toFinset.mp h
    have he := congrArg ZMod.val h'
    rw [ZMod.val_cast_of_lt (hr r hm), ZMod.val_cast_of_lt hx] at he
    rwa [← he]
  · exact fun h => ⟨x, List.mem_toFinset.mpr h, rfl⟩

/-- The assignment is nonnegative. -/
private theorem mass_nonneg (hw : WidthsHold A (b : ZMod e) a w)
    (ha : minimum ≤ a) (has : a ≤ cutoff) (v : Variable) : 0 ≤ mass a w v := by
  cases v <;> simp [mass, hw.nonneg, sub_nonneg.mpr ha, sub_nonneg.mpr has]

/-- Every available base row and every chosen row on the path holds. -/
private theorem base_sound [NeZero e] (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e))
    (hr : ∀ r ∈ support, r < e) (hw : WidthsHold A (b : ZMod e) a w)
    (ha : minimum ≤ a) (has : a ≤ cutoff) (path : List Row)
    (hpath : ∀ row ∈ path, RowFits e support (mass a w) row) (row : Row)
    (hav : available support path row = true) : RowFits e support (mass a w) row := by
  have hm (r : ℕ) (h : r ∈ support) : (r : ZMod e) ∈ A :=
    (cast_mem_iff hA hr (hr r h)).mpr h
  cases row with
  | site x =>
    have hx := mem_iff.mp hav
    refine ⟨by simpa [positive, vars] using hx, by simp [negative], ?_⟩
    have hs := hw.site x (hm x hx)
    show ([Variable.width x].map (mass a w)).sum - (([] : List Variable).map (mass a w)).sum ≤
      ((1720 : ℕ) : ℝ) / 7500
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
    unfold cutoff at hs
    unfold minimum at ha
    push_cast
    linarith
  | siteOffset x =>
    have hx := mem_iff.mp hav
    refine ⟨by simpa [positive, vars] using hx, by simp [negative], ?_⟩
    have hs := hw.site x (hm x hx)
    show ([Variable.width x, Variable.offset].map (mass a w)).sum -
      (([] : List Variable).map (mass a w)).sum ≤ ((1720 : ℕ) : ℝ) / 7500
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
    unfold cutoff at hs
    unfold minimum
    push_cast
    linarith
  | translation x y =>
    obtain ⟨hx, hy⟩ : x ∈ support ∧ y ∈ support := by
      simpa only [available, Bool.and_eq_true, mem_iff] using hav
    let z := (x + y) % e
    have hz : (z : ZMod e) = (x : ZMod e) + y := by
      simp [z, ZMod.natCast_mod, Nat.cast_add]
    have hs := hw.translation x (hm x hx) y (hm y hy)
    rw [← hz] at hs
    refine ⟨?_, ?_, ?_⟩
    · simp [positive, vars, hx, hy]
    · by_cases hp : z ∈ support
      · simp [negative, z, Nat.add_eq, nat_mod, mem_iff.mpr hp, vars, hp]
      · have hfalse : mem z support = false := Bool.eq_false_iff.mpr fun h => hp (mem_iff.mp h)
        simp [negative, z, Nat.add_eq, nat_mod, hfalse]
    · by_cases hp : z ∈ support
      · show ([Variable.width x, Variable.width y].map (mass a w)).sum -
            ((cond (mem z support) [Variable.width z] []).map (mass a w)).sum ≤
          ((1750 : ℕ) : ℝ) / 7500
        rw [mem_iff.mpr hp]
        simp only [Bool.cond_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, mass]
        unfold cutoff at hs
        push_cast
        linarith
      · have ho : w z = 0 := hw.offSupport z fun hzmem => hp
          ((cast_mem_iff hA hr (Nat.mod_lt _ (Nat.pos_of_neZero e))).mp hzmem)
        have hfalse : mem z support = false := Bool.eq_false_iff.mpr fun h => hp (mem_iff.mp h)
        rw [ho, sub_zero] at hs
        show ([Variable.width x, Variable.width y].map (mass a w)).sum -
            ((cond (mem z support) [Variable.width z] []).map (mass a w)).sum ≤
          ((1750 : ℕ) : ℝ) / 7500
        rw [hfalse]
        simp only [Bool.cond_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, sub_zero, mass]
        unfold cutoff at hs
        push_cast
        linarith
  | offset =>
    refine ⟨by simp [positive, vars], by simp [negative], ?_⟩
    show ([Variable.offset].map (mass a w)).sum - (([] : List Variable).map (mass a w)).sum ≤
      ((1720 : ℕ) : ℝ) / 7500
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
    unfold cutoff at has
    unfold minimum
    push_cast
    linarith
  | slack =>
    refine ⟨by simp [positive, vars], by simp [negative], ?_⟩
    show ([Variable.slack].map (mass a w)).sum - (([] : List Variable).map (mass a w)).sum ≤
      ((1720 : ℕ) : ℝ) / 7500
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
    unfold cutoff
    unfold minimum at ha
    push_cast
    linarith
  | sumAux =>
    refine ⟨by simp [positive, vars], by simp [negative], ?_⟩
    show ([Variable.offset, Variable.slack].map (mass a w)).sum -
      (([] : List Variable).map (mass a w)).sum ≤ ((1720 : ℕ) : ℝ) / 7500
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
    unfold cutoff minimum
    push_cast
    linarith
  | light x y => exact hpath _ (mem_iff.mp hav)
  | tail x y rest => exact hpath _ (mem_iff.mp hav)

/-- At a split, the light row or the tail row holds. -/
private theorem split_sound {x y : ℕ} {rest : List ℕ}
    (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e))
    (hr : ∀ r ∈ support, r < e) (hw : WidthsHold A (b : ZMod e) a w)
    (hc : splitOK e b support x y rest = true) :
    RowFits e support (mass a w) (.light x y) ∨
      RowFits e support (mass a w) (.tail x y rest) := by
  simp only [splitOK, Bool.and_eq_true, mem_iff, List.all_eq_true, Nat.beq_eq, Nat.ble_eq,
    Nat.add_eq, Nat.mul_eq, nat_mod, sum_eq] at hc
  obtain ⟨⟨⟨⟨hx, hy⟩, hr'⟩, hb⟩, hh⟩ := hc
  have hm (r : ℕ) (h : r ∈ support) : (r : ZMod e) ∈ A :=
    (cast_mem_iff hA hr (hr r h)).mpr h
  have hb' : (x : ZMod e) + y + (rest.map fun r : ℕ => (r : ZMod e)).sum = b := by
    have hh' := congrArg (fun r : ℕ => (r : ZMod e)) hb
    simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_list_sum] using hh'
  rcases hw.disjunction x (hm x hx) y (hm y hy) (rest.map fun r : ℕ => (r : ZMod e))
      (by simpa only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        using fun r hrmem => hm r (hr' r hrmem)) hb' with hl | ht
  · left
    refine ⟨by simp [positive, vars, hx, hy], by simp [negative, vars], ?_⟩
    show ([Variable.width x, Variable.width y].map (mass a w)).sum -
        ([Variable.offset].map (mass a w)).sum ≤ ((1780 : ℕ) : ℝ) / 7500
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mass]
    unfold cutoff at hl
    unfold minimum
    push_cast
    linarith
  · right
    refine ⟨?_, by simp [negative], ?_⟩
    · intro v hv
      simp only [positive, List.mem_cons, List.mem_map] at hv
      rcases hv with rfl | rfl | ⟨r, hmem, rfl⟩
      · simp [vars, hx]
      · simp [vars, hy]
      · simp [vars, hr' _ hmem]
    · show ((Variable.width x :: Variable.width y :: rest.map Variable.width).map (mass a w)).sum -
          (([] : List Variable).map (mass a w)).sum ≤
        ((Nat.sub (Nat.mul 1750 (Nat.add rest.length 2)) 7500 : ℕ) : ℝ) / 7500
      rw [Nat.sub_eq, Nat.mul_eq, Nat.add_eq, Nat.cast_sub hh]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sub_zero, List.map_map,
        Function.comp_def, mass]
      simp only [List.length_map, List.map_map, Function.comp_def] at ht
      unfold cutoff at ht
      push_cast at ht ⊢
      linarith

/-- A checked tree bounds the assignment's sum given the rows on its path. -/
private theorem check_sound_aux [NeZero e]
    (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e)) (hr : ∀ r ∈ support, r < e)
    (hw : WidthsHold A (b : ZMod e) a w)
    (ha : minimum ≤ a) (has : a ≤ cutoff) (tree : WidthTree) (path : List Row)
    (hpath : ∀ row ∈ path, RowFits e support (mass a w) row)
    (h : tree.check e b support path = true) :
    ∑ v ∈ (vars support).toFinset, mass a w v ≤ (e : ℝ) / 30 + 1720 / 7500 := by
  induction tree generalizing path with
  | dual scale rows =>
    exact dualOK_sound (mass_nonneg hw ha has) (base_sound hA hr hw ha has path hpath) h
  | split x y rest light heavy ihl ihh =>
    simp only [WidthTree.check, Bool.and_eq_true] at h
    rcases split_sound hA hr hw h.1.1 with hl | hh
    · exact ihl _ (by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hl hpath) h.1.2
    · exact ihh _ (by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hh hpath) h.2

/-- The assignment's sum is the width sum plus the cutoff less the minimum. -/
private theorem sum_mass (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e))
    (hr : ∀ r ∈ support, r < e) :
    ∑ v ∈ (vars support).toFinset, mass a w v = (∑ z ∈ A, w z) + cutoff - minimum := by
  have hw' : Function.Injective Variable.width := fun _ _ h => by cases h; rfl
  have hin : Set.InjOn (fun r : ℕ => (r : ZMod e)) (support.toFinset : Set ℕ) := by
    intro x hx y hy h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (hr x (List.mem_toFinset.mp hx)),
      ZMod.val_cast_of_lt (hr y (List.mem_toFinset.mp hy))] at h'
  rw [hA, Finset.sum_image hin]
  have hslack : Variable.slack ∉ support.toFinset.image Variable.width := by simp
  have hoffset :
      Variable.offset ∉ insert Variable.slack (support.toFinset.image Variable.width) := by
    simp
  simp only [vars, List.toFinset_cons, toFinset_map_image, Finset.sum_insert hoffset,
    Finset.sum_insert hslack, Finset.sum_image hw'.injOn, mass]
  ring

end WidthKernel

/-- A checked target-word split tree bounds the total width of its support. -/
theorem widthTree_sound {e b : ℕ} [NeZero e] {A : Finset (ZMod e)} {support : List ℕ}
    {a : ℝ} {w : ZMod e → ℝ} {tree : WidthTree}
    (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e)) (hAn : A.Nonempty)
    (hr : ∀ r ∈ support, r < e) (hw : WidthsHold A (b : ZMod e) a w)
    (ha : minimum ≤ a) (h : tree.check e b support = true) :
    ∑ z ∈ A, w z ≤ (e : ℝ) / 30 := by
  obtain ⟨z, hz⟩ := hAn
  have has : a ≤ cutoff := by linarith [hw.site z hz, hw.nonneg z]
  have hbound := WidthKernel.check_sound_aux hA hr hw ha has tree [] (by simp) h
  rw [WidthKernel.sum_mass hA hr] at hbound
  norm_num [cutoff, minimum] at hbound
  linarith

end Erdos361.Certificates.Row0Missing13
