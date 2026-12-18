module

public import Erdos361.Certificates.Row25Missing13.Rows
public import Erdos361.Certificates.Row25Missing13.WidthChecker
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
import Erdos361.Certificates.Row0Missing13.Rows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the row-25 missing-thirteen width checker

The assignment puts the cutoff in the shift `47/200 - s`, so the rows hold with constant right
sides for every cutoff of the row, and the weighted objective is the width sum plus
`3e/13 * (47/200 - s)` and a constant.
-/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

open Row0Missing13 (toFinset_map_image)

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
  rowValue e support m row ≤ (rhs row : ℝ) / 1800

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
    ∑ v ∈ (vars support).toFinset, coeff e support row v * m v ≤ (rhs row : ℝ) / 1800 := by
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
    (rows.map fun p => ((p.1 : ℝ) / scale) * ((rhs p.2 : ℝ) / 1800)).sum =
      (cost rows : ℝ) / (scale * 1800) := by
  rw [cast_cost]
  induction rows with
  | nil => simp
  | cons p rows ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- A checked dual bounds the weighted sum of a nonnegative assignment satisfying its rows. -/
private theorem dualOK_sound {e : ℕ} {support : List ℕ} {path : List Row} {scale : ℕ}
    {rows : List (ℕ × Row)} {m : Variable → ℝ} (hm : ∀ v, 0 ≤ m v)
    (ha : ∀ row, available support path row = true → RowFits e support m row)
    (hc : dualOK e support path scale rows = true) :
    ∑ v ∈ (vars support).toFinset, (weight e v : ℝ) / 13 * m v ≤
      (63 * (e : ℝ) + 378) / 1800 := by
  simp only [dualOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Nat.add_eq, Nat.mul_eq] at hc
  obtain ⟨⟨⟨hs, hrows⟩, hload⟩, hcost⟩ := hc
  have hs' : (0 : ℝ) < scale := by exact_mod_cast hs
  let y (p : ℕ × Row) : ℝ := (p.1 : ℝ) / scale
  have hy (p : ℕ × Row) : 0 ≤ y p := div_nonneg (Nat.cast_nonneg p.1) hs'.le
  calc
    _ ≤ ∑ v ∈ (vars support).toFinset,
          (rows.map fun p => y p * coeff e support p.2 v).sum * m v := by
      refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_right ?_ (hm v)
      rw [weighted_load, le_div_iff₀ hs']
      have h := hload v (List.mem_toFinset.mp hv)
      have h' : (scale : ℝ) * weight e v + 13 * load (negative e support) v rows ≤
          13 * load positive v rows := by
        exact_mod_cast h
      linarith
    _ = (rows.map fun p => y p * ∑ v ∈ (vars support).toFinset,
          coeff e support p.2 v * m v).sum :=
      sum_load_mul_finset rows _ y (fun p => coeff e support p.2) m
    _ ≤ (rows.map fun p => y p * ((rhs p.2 : ℝ) / 1800)).sum :=
      List.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (ha p.2 (hrows p hp).2).linear (hy p)
    _ ≤ _ := by
      rw [weighted_cost, div_le_iff₀ (by positivity : (0 : ℝ) < scale * 1800)]
      have h' : (cost rows : ℝ) ≤ scale * (63 * (e : ℝ) + 378) := by exact_mod_cast hcost
      convert h' using 1
      field_simp

variable {e b : ℕ} {s : ℝ} {A : Finset (ZMod e)} {support : List ℕ} {a : ℝ} {w : ZMod e → ℝ}

/-- The assignment of widths, offset, slack and shift. -/
private noncomputable def mass (s a : ℝ) (w : ZMod e → ℝ) : Variable → ℝ
  | .width r => w r
  | .offset => a - minimum
  | .slack => 47 / 200 - a
  | .shift => 47 / 200 - s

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
private theorem mass_nonneg (hhi : s ≤ 47 / 200) (hw : WidthsHold s A (b : ZMod e) a w)
    (ha : minimum ≤ a) (has : a ≤ s) (v : Variable) : 0 ≤ mass s a w v := by
  cases v with
  | width r => exact hw.nonneg r
  | offset => exact sub_nonneg.mpr ha
  | slack => exact sub_nonneg.mpr (has.trans hhi)
  | shift => exact sub_nonneg.mpr hhi

/-- Every available base row and every chosen row on the path holds. -/
private theorem base_sound [NeZero e] (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e))
    (hr : ∀ r ∈ support, r < e) (hw : WidthsHold s A (b : ZMod e) a w)
    (ha : minimum ≤ a) (has : a ≤ s) (path : List Row)
    (hpath : ∀ row ∈ path, RowFits e support (mass s a w) row) (row : Row)
    (hav : available support path row = true) : RowFits e support (mass s a w) row := by
  have hm (r : ℕ) (h : r ∈ support) : (r : ZMod e) ∈ A :=
    (cast_mem_iff hA hr (hr r h)).mpr h
  cases row with
  | site x =>
    have hx := mem_iff.mp hav
    refine ⟨by simpa [positive, vars] using hx, by simp [negative], ?_⟩
    have hs := hw.site x (hm x hx)
    show ([Variable.width x].map (mass s a w)).sum -
      (([] : List Variable).map (mass s a w)).sum ≤ ((378 : ℕ) : ℝ) / 1800
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
    unfold minimum at ha
    push_cast
    linarith
  | siteOffset x =>
    have hx := mem_iff.mp hav
    refine ⟨by simpa [positive, vars] using hx, by simp [negative], ?_⟩
    have hs := hw.site x (hm x hx)
    show ([Variable.width x, Variable.offset, Variable.shift].map (mass s a w)).sum -
      (([] : List Variable).map (mass s a w)).sum ≤ ((378 : ℕ) : ℝ) / 1800
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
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
      · show ([Variable.width x, Variable.width y, Variable.shift].map (mass s a w)).sum -
            ((cond (mem z support) [Variable.width z] []).map (mass s a w)).sum ≤
          ((423 : ℕ) : ℝ) / 1800
        rw [mem_iff.mpr hp]
        simp only [Bool.cond_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, mass]
        push_cast
        linarith
      · have ho : w z = 0 := hw.offSupport z fun hzmem => hp
          ((cast_mem_iff hA hr (Nat.mod_lt _ (Nat.pos_of_neZero e))).mp hzmem)
        have hfalse : mem z support = false := Bool.eq_false_iff.mpr fun h => hp (mem_iff.mp h)
        rw [ho, sub_zero] at hs
        show ([Variable.width x, Variable.width y, Variable.shift].map (mass s a w)).sum -
            ((cond (mem z support) [Variable.width z] []).map (mass s a w)).sum ≤
          ((423 : ℕ) : ℝ) / 1800
        rw [hfalse]
        simp only [Bool.cond_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, sub_zero, mass]
        push_cast
        linarith
  | offset =>
    refine ⟨by simp [positive, vars], by simp [negative], ?_⟩
    show ([Variable.offset].map (mass s a w)).sum - (([] : List Variable).map (mass s a w)).sum ≤
      ((378 : ℕ) : ℝ) / 1800
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
    unfold minimum
    push_cast
    linarith
  | slack =>
    refine ⟨by simp [positive, vars], by simp [negative], ?_⟩
    show ([Variable.slack].map (mass s a w)).sum - (([] : List Variable).map (mass s a w)).sum ≤
      ((378 : ℕ) : ℝ) / 1800
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
    unfold minimum at ha
    push_cast
    linarith
  | sumAux =>
    refine ⟨by simp [positive, vars], by simp [negative], ?_⟩
    show ([Variable.offset, Variable.slack].map (mass s a w)).sum -
      (([] : List Variable).map (mass s a w)).sum ≤ ((378 : ℕ) : ℝ) / 1800
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
    unfold minimum
    push_cast
    linarith
  | shift =>
    refine ⟨by simp [positive, vars], by simp [negative], ?_⟩
    show ([Variable.shift].map (mass s a w)).sum - (([] : List Variable).map (mass s a w)).sum ≤
      ((13 : ℕ) : ℝ) / 1800
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero, mass]
    push_cast
    linarith
  | light x y => exact hpath _ (mem_iff.mp hav)
  | tail x y rest => exact hpath _ (mem_iff.mp hav)

/-- At a split, the light row or the tail row holds. -/
private theorem split_sound {x y : ℕ} {rest : List ℕ}
    (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e))
    (hr : ∀ r ∈ support, r < e) (hw : WidthsHold s A (b : ZMod e) a w)
    (hc : splitOK e b support x y rest = true) :
    RowFits e support (mass s a w) (.light x y) ∨
      RowFits e support (mass s a w) (.tail x y rest) := by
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
    show ([Variable.width x, Variable.width y, Variable.shift].map (mass s a w)).sum -
        ([Variable.offset].map (mass s a w)).sum ≤ ((468 : ℕ) : ℝ) / 1800
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mass]
    unfold minimum
    push_cast
    linarith
  · right
    refine ⟨?_, by simp [negative], ?_⟩
    · intro v hv
      simp only [positive, List.mem_append, List.mem_cons, List.mem_map,
        List.mem_replicate] at hv
      rcases hv with (rfl | rfl | ⟨r, hmem, rfl⟩) | ⟨-, rfl⟩
      · simp [vars, hx]
      · simp [vars, hy]
      · simp [vars, hr' _ hmem]
      · simp [vars]
    · show ((Variable.width x :: Variable.width y :: rest.map Variable.width ++
            List.replicate (Nat.add rest.length 2) Variable.shift).map (mass s a w)).sum -
          (([] : List Variable).map (mass s a w)).sum ≤
        ((Nat.sub (Nat.mul 423 (Nat.add rest.length 2)) 1800 : ℕ) : ℝ) / 1800
      rw [Nat.sub_eq, Nat.mul_eq, Nat.add_eq, Nat.cast_sub hh]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate,
        List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, nsmul_eq_mul,
        sub_zero, List.map_map, Function.comp_def, mass]
      simp only [List.length_map, List.map_map, Function.comp_def] at ht
      push_cast at ht ⊢
      linarith

/-- A checked tree bounds the assignment's weighted sum given the rows on its path. -/
private theorem check_sound_aux [NeZero e] (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e)) (hr : ∀ r ∈ support, r < e)
    (hw : WidthsHold s A (b : ZMod e) a w)
    (ha : minimum ≤ a) (has : a ≤ s) (tree : WidthTree) (path : List Row)
    (hpath : ∀ row ∈ path, RowFits e support (mass s a w) row)
    (h : tree.check e b support path = true) :
    ∑ v ∈ (vars support).toFinset, (weight e v : ℝ) / 13 * mass s a w v ≤
      (63 * (e : ℝ) + 378) / 1800 := by
  induction tree generalizing path with
  | dual scale rows =>
    exact dualOK_sound (mass_nonneg hhi hw ha has) (base_sound hlo hhi hA hr hw ha has path hpath)
      h
  | split x y rest light heavy ihl ihh =>
    simp only [WidthTree.check, Bool.and_eq_true] at h
    rcases split_sound hA hr hw h.1.1 with hl | hh
    · exact ihl _ (by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hl hpath) h.1.2
    · exact ihh _ (by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro hh hpath) h.2

/-- The assignment's weighted sum is the width sum, the span `47/200 - minimum` and the
weighted shift. -/
private theorem sum_mass (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e))
    (hr : ∀ r ∈ support, r < e) :
    ∑ v ∈ (vars support).toFinset, (weight e v : ℝ) / 13 * mass s a w v =
      (∑ z ∈ A, w z) + (47 / 200 - minimum) + 3 * e / 13 * (47 / 200 - s) := by
  have hw' : Function.Injective Variable.width := fun _ _ h => by cases h; rfl
  have hin : Set.InjOn (fun r : ℕ => (r : ZMod e)) (support.toFinset : Set ℕ) := by
    intro x hx y hy h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (hr x (List.mem_toFinset.mp hx)),
      ZMod.val_cast_of_lt (hr y (List.mem_toFinset.mp hy))] at h'
  rw [hA, Finset.sum_image hin]
  have hshift : Variable.shift ∉ support.toFinset.image Variable.width := by simp
  have hslack :
      Variable.slack ∉ insert Variable.shift (support.toFinset.image Variable.width) := by
    simp
  have hoffset : Variable.offset ∉
      insert Variable.slack (insert Variable.shift (support.toFinset.image Variable.width)) := by
    simp
  simp only [vars, List.toFinset_cons, toFinset_map_image, Finset.sum_insert hoffset,
    Finset.sum_insert hslack, Finset.sum_insert hshift, Finset.sum_image hw'.injOn, mass,
    weight, Nat.mul_eq]
  push_cast
  rw [← Finset.mul_sum]
  ring

end WidthKernel

/-- A checked target-word split tree bounds the total width of its support by `e * bound s`
for every cutoff `s` of the row. -/
theorem widthTree_sound {e b : ℕ} [NeZero e] {s : ℝ} {A : Finset (ZMod e)} {support : List ℕ}
    {a : ℝ} {w : ZMod e → ℝ} {tree : WidthTree} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (hA : A = support.toFinset.image fun r : ℕ => (r : ZMod e)) (hAn : A.Nonempty)
    (hr : ∀ r ∈ support, r < e) (hw : WidthsHold s A (b : ZMod e) a w)
    (ha : minimum ≤ a) (h : tree.check e b support = true) :
    ∑ z ∈ A, w z ≤ e * bound s := by
  obtain ⟨z, hz⟩ := hAn
  have has : a ≤ s := by linarith [hw.site z hz, hw.nonneg z]
  have hbound := WidthKernel.check_sound_aux hlo hhi hA hr hw ha has tree [] (by simp) h
  rw [WidthKernel.sum_mass hA hr] at hbound
  norm_num [minimum] at hbound
  unfold bound
  linarith

end Erdos361.Certificates.Row25Missing13
