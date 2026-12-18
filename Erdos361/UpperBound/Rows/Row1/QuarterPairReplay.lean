module

public import Erdos361.UpperBound.Rows.Row1.QuarterPair
import Erdos361.Certificates.Dense.Sound
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
public import Erdos361.Certificates.Row0FixedTop.Sound
import Erdos361.Certificates.Row0Missing13.CensusBounds
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact width comparisons for the quarter-pair supports -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row1.QuarterPairReplay

open Certificates (nat_lor)
open Certificates.Row0Missing13.CensusKernel
open Certificates.Row0FixedTop (rootSums rootSums_represents)

def cutoff : ℚ := 79 / 280

/-- The four groups in the physical word rows. -/
def groupMask (sums : Sums) : ℕ → ℕ
  | 0 => 1
  | 1 => sums.one
  | 2 => sums.two
  | 3 => sums.three
  | _ => 0

/-- The residue left after a word of total value `w`. -/
def complement (e b w : ℕ) : ℕ := (b + e - w % e) % e

/-- A word row, a one-site bound, or the reflected bound on the zero label. -/
inductive Row where
  | zero
  | site (r : ℕ)
  | word (j : ℕ) (w : List ℕ)

/-- The labels that a row charges. -/
def Row.labels : Row → List ℕ
  | .zero => [0]
  | .site r => [r]
  | .word _ w => w

/-- The constant term of a row's bound. -/
def Row.intercept : Row → ℚ
  | .zero | .site _ => cutoff
  | .word j w => (w.length : ℚ) * cutoff - 1 + (j : ℚ) / 4

/-- The coefficient of the last gap in a row's bound. -/
def Row.slope : Row → ℚ
  | .zero => -(1 / 2)
  | .site _ => 0
  | .word j _ => if j = 0 then 1 else 0

/-- A valid row only uses the active labels and, for a word, a checked complement. -/
def Row.valid (e b : ℕ) (sums : Sums) (active : ℕ) : Row → Bool
  | .zero => true
  | .site r => decide (r < e) && active.testBit r
  | .word j w => decide (j < 4) &&
    w.all (fun r => decide (r < e) && active.testBit r) &&
    (groupMask sums j).testBit (complement e b w.sum)

abbrev Dual := List (Row × ℚ)

/-- The affine bound for a dual is largest at zero when its combined slope is nonpositive. -/
def dualOK (e b : ℕ) (sums : Sums) (active : ℕ) (dual : Dual) : Bool :=
  dual.all (fun p => decide (0 ≤ p.2) && p.1.valid e b sums active) &&
    (0 :: labels e active).all (fun r => decide (1 ≤
      (dual.map fun p => p.2 * (p.1.labels.count r : ℚ)).sum)) &&
    decide ((dual.map fun p => p.2 * p.1.slope).sum ≤ 0) &&
    decide ((dual.map fun p => p.2 * p.1.intercept).sum ≤ (e : ℚ) / 20)

/-- The remaining supports after the independent bounds on five gap intervals. -/
def hardDual : ℕ → ℕ → ℕ → ℕ → Dual
  | 11, 1, 1057, 1056 =>
    [(.zero, 1),
      (.word 0 [5, 5, 5, 5, 5, 5, 5, 5, 5], (1 / 12)),
      (.word 0 [5, 10, 10, 10, 10], (1 / 4))]
  | 11, 1, 1057, 1072 =>
    [(.zero, 1),
      (.word 1 [4, 4, 10], (1 / 3)),
      (.word 0 [5, 5, 5, 5, 5, 5, 5, 5, 5], (1 / 9)),
      (.word 1 [4, 10, 10], (1 / 3))]
  | 11, 1, 1537, 1536 =>
    [(.zero, 1),
      (.word 0 [9, 9, 9, 9, 9], (1 / 5)),
      (.word 0 [10, 10, 10, 10, 10, 10, 10, 10, 10, 10], (1 / 10))]
  | 11, 1, 1537, 1792 =>
    [(.zero, 1),
      (.word 0 [8, 8, 8, 10], (1 / 3)),
      (.word 1 [9, 9, 9, 9], (1 / 8)),
      (.word 0 [9, 9, 9, 9, 9], (1 / 10)),
      (.word 0 [10, 10, 10, 10, 10, 10, 10, 10, 10, 10], (1 / 15))]
  | 13, 1, 4161, 6240 =>
    [(.zero, 1),
      (.word 0 [5, 11, 11], (5 / 16)),
      (.word 1 [5, 5, 11], (5 / 16)),
      (.word 1 [5, 11, 12], (1 / 16)),
      (.word 0 [6, 12, 12, 12, 12, 12], (3 / 16)),
      (.site 6, (13 / 16))]
  | 13, 1, 6145, 7168 =>
    [(.zero, 1),
      (.word 0 [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], (1 / 12)),
      (.word 0 [10, 10, 10, 10], (1 / 4)),
      (.word 0 [11, 11, 11, 11, 11, 11], (1 / 6))]
  | 13, 1, 6145, 7680 =>
    [(.zero, 1),
      (.word 0 [9, 9, 9], (5 / 18)),
      (.word 1 [10, 10, 10, 12], (1 / 3)),
      (.word 0 [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], (1 / 18)),
      (.word 0 [11, 11, 11, 11, 11, 11], (1 / 6)),
      (.word 1 [9, 9, 9], (1 / 18))]
  | 17, 1, 114689, 120832 =>
    [(.zero, 1),
      (.word 0 [11, 11, 14, 16], (1 / 4)),
      (.word 2 [11, 14, 16], (1 / 2)),
      (.word 1 [12, 12, 14], (1 / 8)),
      (.word 0 [12, 12, 12, 16], (1 / 4)),
      (.site 14, (1 / 8)),
      (.site 15, 1)]
  | 17, 1, 114689, 124928 =>
    [(.zero, 1),
      (.word 0 [15, 15, 15, 15, 15, 15, 15, 15], (1 / 20)),
      (.word 1 [11, 11, 16], (1 / 2)),
      (.word 0 [13, 13, 13, 13], (1 / 4)),
      (.word 0 [14, 14, 14, 14, 14, 16], (1 / 5)),
      (.site 15, (3 / 5)),
      (.site 16, (3 / 10))]
  | 17, 1, 114689, 126976 =>
    [(.zero, 1),
      (.word 0 [12, 12, 12, 16], (1 / 3)),
      (.word 1 [14, 14, 14, 14, 16], (19 / 96)),
      (.word 1 [13, 13, 13, 16], (1 / 3)),
      (.word 0 [14, 14, 14, 14, 14, 16], (1 / 24)),
      (.word 0 [15, 15, 15, 15, 15, 15, 15, 15], (1 / 8)),
      (.site 16, (3 / 32))]
  | 17, 1, 114689, 129024 =>
    [(.zero, 1),
      (.word 0 [12, 12, 12, 16], (18 / 91)),
      (.word 1 [12, 12, 14], (37 / 182)),
      (.word 0 [13, 13, 13, 13], (1 / 7)),
      (.word 1 [11, 11, 16], (1 / 2)),
      (.word 0 [14, 14, 14, 14, 14, 16], (29 / 182)),
      (.word 1 [13, 13, 13, 16], (1 / 7)),
      (.site 15, 1)]
  | 19, 1, 393985, 459648 =>
    [(.zero, 1),
      (.word 0 [7, 16, 16], (1 / 9)),
      (.word 0 [8, 17, 17, 17, 18], (1 / 3)),
      (.word 1 [7, 8, 16], (2 / 3)),
      (.word 1 [7, 7, 16], (1 / 9)),
      (.site 9, 1),
      (.site 18, (2 / 3))]
  | 23, 1, 8126465, 8355840 =>
    [(.zero, 1),
      (.word 1 [18, 18, 18, 21], (19 / 63)),
      (.word 2 [15, 19], (2 / 3)),
      (.word 3 [16], 1),
      (.word 0 [17, 17, 17, 19], (1 / 3)),
      (.word 0 [18, 18, 18, 18, 21], (1 / 42)),
      (.word 1 [15, 15, 22], (1 / 6)),
      (.word 0 [20, 20, 20, 20, 20, 20, 20, 22], (1 / 7)),
      (.site 21, (85 / 126)),
      (.site 22, (29 / 42))]
  | _, _, _, _ => []

private theorem cast_complement {e b w : ℕ} (he : 0 < e) :
    (complement e b w : ZMod e) = (b : ZMod e) - w := by
  have h := Nat.mod_lt w he
  unfold complement
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    add_zero, ZMod.natCast_mod]

private theorem decode_group {e : ℕ} [NeZero e] {sums : Sums} {D : Finset (ZMod e)}
    (h : Represents sums D) (j : Fin 4) :
    decode e (groupMask sums j.val) = quarterPairGroups D j := by
  fin_cases j
  · simpa [groupMask, quarterPairGroups, rootSums] using
      (rootSums_represents (d := e)).one
  · simpa [groupMask, quarterPairGroups, power_one] using h.one
  · simpa [groupMask, quarterPairGroups, power_two] using h.two
  · have hp : power 3 D = (D + D) + D := by
      change power 2 D + D = _
      rw [power_two]
    simpa [groupMask, quarterPairGroups, hp] using h.three

private theorem word_row {e b active : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hD : Represents sums D)
    (hw : QuarterPairWidths (b : ZMod e) D (decode e active) z μ) {j : Fin 4} {w : List ℕ}
    (hword : ∀ r ∈ w, r < e ∧ active.testBit r = true)
    (hhit : (groupMask sums j.val).testBit (complement e b w.sum) = true) :
    (w.map (fun r : ℕ => μ r)).sum ≤
      (w.length : ℝ) * (79 / 280) - 1 + quarterPairHeight z j := by
  have hcomp : complement e b w.sum < e := Nat.mod_lt _ (NeZero.pos e)
  have hmem := (natCast_mem_decode hcomp).mpr hhit
  rw [decode_group hD, cast_complement (NeZero.pos e)] at hmem
  let g (i : Fin w.length) : ZMod e := w[i.val]
  have hsum : ∑ i, g i = (w.sum : ZMod e) := by
    simp only [g, Nat.cast_list_sum, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  have h := hw.word w.length g j (fun i =>
    (natCast_mem_decode (hword _ (List.getElem_mem i.isLt)).1).mpr
      (hword _ (List.getElem_mem i.isLt)).2) (by rwa [hsum])
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact h

private theorem row_bound {e b active : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hD : Represents sums D)
    (hw : QuarterPairWidths (b : ZMod e) D (decode e active) z μ) {r : Row}
    (hr : r.valid e b sums active = true) :
    (∀ i ∈ r.labels, i ∈ (0 :: labels e active).toFinset) ∧
      (r.labels.map (fun i : ℕ => μ i)).sum ≤ (r.intercept : ℝ) + (r.slope : ℝ) * z := by
  cases r with
  | zero =>
    simp only [Row.labels, List.mem_singleton, List.map_singleton, List.sum_singleton,
      Row.intercept, Row.slope, Nat.cast_zero, cutoff]
    exact ⟨by simp, by push_cast; linarith [hw.zero]⟩
  | site r =>
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at hr
    have hm : r ∈ labels e active := List.mem_filter.mpr ⟨List.mem_range.mpr hr.1, hr.2⟩
    simp only [Row.labels, List.mem_singleton, List.map_singleton, List.sum_singleton,
      Row.intercept, Row.slope, cutoff, Rat.cast_zero, zero_mul, add_zero]
    exact ⟨by simp [hm], by simpa [cutoff] using hw.site (r : ZMod e)⟩
  | word j w =>
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
    have h := word_row hD hw (j := ⟨j, hr.1.1⟩) hr.1.2 hr.2
    constructor
    · intro i hi
      have hi' := hr.1.2 i hi
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_filter.mpr
        ⟨List.mem_range.mpr hi'.1, hi'.2⟩))
    · simp only [Row.labels, Row.intercept, Row.slope, cutoff]
      by_cases hj : j = 0
      · subst j
        simp [quarterPairHeight] at h
        push_cast
        simp
        linarith
      · have hj' : (⟨j, hr.1.1⟩ : Fin 4) ≠ 0 := fun he => hj (Fin.ext_iff.mp he)
        rw [quarterPairHeight, ite_eq_right hj'] at h
        simp only [ite_eq_right hj]
        push_cast
        linarith

private theorem sum_cast_labels {e active : ℕ} [NeZero e] (μ : ZMod e → ℝ)
    (h : ∀ r, r ∉ insert 0 (decode e active) → μ r = 0) :
    ∑ r : ZMod e, μ r = ∑ i ∈ (0 :: labels e active).toFinset, μ (i : ZMod e) := by
  classical
  have himage : ((0 :: labels e active).toFinset.image fun x : ℕ => (x : ZMod e)) =
      insert 0 (decode e active) := by simp [decode]
  rw [← Finset.sum_subset (Finset.subset_univ (insert 0 (decode e active))) (fun r _ hr => h r hr),
    ← himage]
  apply Finset.sum_image
  intro i hi j hj hij
  have hlt (r : ℕ) (hr : r ∈ (0 :: labels e active).toFinset) : r < e := by
    rcases List.mem_cons.mp (List.mem_toFinset.mp hr) with rfl | hr'
    · exact NeZero.pos e
    · exact lt_of_mem_labels hr'
  have hv := congrArg ZMod.val hij
  rwa [ZMod.val_cast_of_lt (hlt i hi), ZMod.val_cast_of_lt (hlt j hj)] at hv

private theorem sum_affine (dual : Dual) (z : ℝ) :
    (dual.map fun p => (p.2 : ℝ) * ((p.1.intercept : ℝ) + (p.1.slope : ℝ) * z)).sum =
      (((dual.map fun p => p.2 * p.1.intercept).sum : ℚ) : ℝ) +
        (((dual.map fun p => p.2 * p.1.slope).sum : ℚ) : ℝ) * z := by
  induction dual with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨r, w⟩
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, ih]
    ring

/-- The exact dual bounds the physical prefix on every allowed last-gap height. -/
theorem dualOK_sound {e b active : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} {dual : Dual} (hD : Represents sums D)
    (hw : QuarterPairWidths (b : ZMod e) D (decode e active) z μ)
    (hok : dualOK e b sums active dual = true) : ∑ r, μ r ≤ (e : ℝ) / 20 := by
  classical
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hrows, hload⟩, hslope⟩, hbound⟩ := hok
  let g (r : ℕ) := μ (r : ZMod e)
  let T := (0 :: labels e active).toFinset
  have hsum := Certificates.sum_le_of_dual_finset dual T (fun p => (p.2 : ℝ))
    (fun p r => (p.1.labels.count r : ℝ))
    (fun p => (p.1.intercept : ℝ) + (p.1.slope : ℝ) * z)
    g (fun r _ => hw.nonneg r)
    (fun p hp => by exact_mod_cast (hrows p hp).1)
    (fun p hp => by
      obtain ⟨hsub, hrow⟩ := row_bound hD hw (hrows p hp).2
      rw [← Certificates.Dense.sum_map_eq_sum_count hsub]
      exact hrow)
    (fun r hr => by
      have h := Rat.cast_le (K := ℝ).mpr (hload r (List.mem_toFinset.mp hr))
      simpa only [Rat.cast_one, Rat.cast_list_sum, List.map_map, Function.comp_def,
        Rat.cast_mul, Rat.cast_natCast] using h)
  rw [sum_affine] at hsum
  rw [sum_cast_labels μ hw.absent]
  have hboundR : (((dual.map fun p => p.2 * p.1.intercept).sum : ℚ) : ℝ) ≤ (e : ℝ) / 20 := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hbound
  have hslopeR : (((dual.map fun p => p.2 * p.1.slope).sum : ℚ) : ℝ) ≤ 0 := by
    exact_mod_cast hslope
  linarith only [hsum, hboundR, mul_nonpos_of_nonpos_of_nonneg hslopeR hw.gap.1]

/-- The upper end of a gap interval controls every nonzero label in that interval. -/
def oneLabelCut (e b : ℕ) (sums : Sums) (cell r j k : ℕ) : ℚ :=
  if (groupMask sums j).testBit (complement e b (k * r)) then
    cutoff - (1 - (if j = 0 then (cell + 1 : ℚ) / 20 else (j : ℚ) / 4)) / (k : ℚ)
  else cutoff

/-- The minimum of the site bound and the repetition bounds in the four tail groups. -/
def oneLabelWidth (e b : ℕ) (sums : Sums) (cell r : ℕ) : ℚ :=
  max 0 (((List.range 4).flatMap fun j => (List.range' 1 e).map fun k =>
    oneLabelCut e b sums cell r j k).foldr min cutoff)

/-- The five upper bounds on a given pool of possible prefix labels. -/
def widthOK (e b : ℕ) (sums : Sums) (pool : ℕ) : Bool :=
  (List.range 5).all fun i => decide
    (cutoff - (i : ℚ) / 40 + ((labels e pool).map (oneLabelWidth e b sums i)).sum ≤ (e : ℚ) / 20)

private theorem oneLabelCut_sound {e b active i r j k : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hD : Represents sums D)
    (hw : QuarterPairWidths (b : ZMod e) D (decode e active) z μ)
    (hz : z ≤ ((i : ℝ) + 1) / 20) (hr : r < e) (hact : active.testBit r = true)
    (hj : j < 4) (hk : 0 < k) : μ (r : ZMod e) ≤ (oneLabelCut e b sums i r j k : ℝ) := by
  unfold oneLabelCut
  split_ifs with hhit hzero
  · have hcomp : (List.replicate k r).sum = k * r := by
      simp only [List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
    have h := word_row hD hw (j := ⟨j, hj⟩) (w := List.replicate k r) (fun p hp => by
      obtain rfl : p = r := List.eq_of_mem_replicate hp
      exact ⟨hr, hact⟩) (by rwa [hcomp])
    have hn : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    simp only [List.map_replicate, List.length_replicate, List.sum_replicate, nsmul_eq_mul] at h
    subst j
    simp [quarterPairHeight] at h
    simp only [cutoff, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_add,
      Rat.cast_one, Rat.cast_natCast]
    apply le_of_mul_le_mul_right _ hn
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith only [h, hz]
  · have hcomp : (List.replicate k r).sum = k * r := by
      simp only [List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
    have h := word_row hD hw (j := ⟨j, hj⟩) (w := List.replicate k r) (fun p hp => by
      obtain rfl : p = r := List.eq_of_mem_replicate hp
      exact ⟨hr, hact⟩) (by rwa [hcomp])
    have hj' : (⟨j, hj⟩ : Fin 4) ≠ 0 := fun h => hzero (Fin.ext_iff.mp h)
    have hn : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    simp only [quarterPairHeight, ite_eq_right hj', List.map_replicate, List.length_replicate,
      List.sum_replicate, nsmul_eq_mul] at h
    simp only [cutoff, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast]
    apply le_of_mul_le_mul_right _ hn
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith only [h]
  · simpa [cutoff] using hw.site (r : ZMod e)

private theorem oneLabelWidth_sound {e b active i r : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hD : Represents sums D)
    (hw : QuarterPairWidths (b : ZMod e) D (decode e active) z μ)
    (hz : z ≤ ((i : ℝ) + 1) / 20) (hr : r < e) (hact : active.testBit r = true) :
    μ (r : ZMod e) ≤ (oneLabelWidth e b sums i r : ℝ) := by
  have hfold (xs : List ℚ) (hxs : ∀ x ∈ xs, μ (r : ZMod e) ≤ (x : ℝ)) :
      μ (r : ZMod e) ≤ ((xs.foldr min cutoff : ℚ) : ℝ) := by
    induction xs with
    | nil => simpa [cutoff] using hw.site (r : ZMod e)
    | cons x xs ih =>
      simp only [List.foldr_cons, Rat.cast_min, le_min_iff]
      exact ⟨hxs x (List.mem_cons_self), ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)⟩
  unfold oneLabelWidth
  rw [Rat.cast_max, Rat.cast_zero]
  apply le_trans _ (le_max_right _ _)
  apply hfold
  intro x hx
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  exact oneLabelCut_sound hD hw hz hr hact (List.mem_range.mp hj)
    (List.mem_range'_1.mp hk).1

/-- An optimistic width bound for a pool controls any subset of its labels. -/
theorem widthOK_sound {e b active pool : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hD : Represents sums D)
    (hw : QuarterPairWidths (b : ZMod e) D (decode e active) z μ)
    (hzero : (0 : ZMod e) ∉ decode e active)
    (hsub : ∀ r < e, active.testBit r = true → pool.testBit r = true)
    (hok : widthOK e b sums pool = true) :
    ∑ r, μ r ≤ (e : ℝ) / 20 := by
  classical
  have hcell : ∃ i : ℕ, i < 5 ∧ (i : ℝ) / 20 ≤ z ∧ z ≤ ((i : ℝ) + 1) / 20 := by
    by_cases h₀ : z ≤ 1 / 20
    · exact ⟨0, by decide, by simpa using hw.gap.1, by simpa using h₀⟩
    by_cases h₁ : z ≤ 2 / 20
    · exact ⟨1, by decide, by linarith, by linarith⟩
    by_cases h₂ : z ≤ 3 / 20
    · exact ⟨2, by decide, by linarith, by linarith⟩
    by_cases h₃ : z ≤ 4 / 20
    · exact ⟨3, by decide, by linarith, by linarith⟩
    exact ⟨4, by decide, by linarith, by linarith [hw.gap.2]⟩
  obtain ⟨i, hi, hlo, hhi⟩ := hcell
  have hcheck : cutoff - (i : ℚ) / 40 +
      ((labels e pool).map (oneLabelWidth e b sums i)).sum ≤ (e : ℚ) / 20 :=
    of_decide_eq_true (List.all_eq_true.mp hok i (List.mem_range.mpr hi))
  have hchecked : (79 / 280 : ℝ) - (i : ℝ) / 40 +
      ((labels e pool).map (fun r => (oneLabelWidth e b sums i r : ℝ))).sum ≤ (e : ℝ) / 20 := by
    have h := Rat.cast_le (K := ℝ).mpr hcheck
    simpa [cutoff, Rat.cast_list_sum, List.map_map, Function.comp_def] using h
  have hzero' : 0 ∉ labels e active := by
    intro h
    exact hzero (by
      simpa only [Nat.cast_zero] using (natCast_mem_decode (NeZero.pos e)).mpr (List.mem_filter.mp h).2)
  have hactive : (labels e active).toFinset ⊆ (labels e pool).toFinset := by
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hr₁, hsub r (List.mem_range.mp hr₁) hr₂⟩)
  have hnd (x : ℕ) : (labels e x).Nodup := List.nodup_range.filter _
  have hsingle (r : ℕ) (hr : r ∈ (labels e active).toFinset) :
      μ (r : ZMod e) ≤ (oneLabelWidth e b sums i r : ℝ) := by
    obtain ⟨hr₁, hr₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
    exact oneLabelWidth_sound hD hw hhi (List.mem_range.mp hr₁) hr₂
  have hsum : ∑ r ∈ (labels e active).toFinset, μ (r : ZMod e) ≤
      ((labels e pool).map (fun r => (oneLabelWidth e b sums i r : ℝ))).sum := by
    rw [← List.sum_toFinset _ (hnd pool)]
    refine (Finset.sum_le_sum hsingle).trans (Finset.sum_le_sum_of_subset_of_nonneg hactive ?_)
    intro r _ _
    exact Rat.cast_nonneg.mpr (le_max_left _ _)
  rw [sum_cast_labels μ hw.absent, List.toFinset_cons, Finset.sum_insert (by simpa using hzero')]
  push_cast
  linarith only [hw.zero, hlo, hsum, hchecked]

/-- Every pair of allowed prefix labels, including zero, must miss the reflected support. -/
def compatible (e b : ℕ) (sums : Sums) (chosen r : ℕ) : Bool :=
  !(sums.one.testBit (complement e b (r + r))) &&
    (0 :: labels e chosen).all (fun q => !sums.one.testBit (complement e b (r + q)))

/-- Check all compatible continuations, stopping when the optimistic pool already fits. -/
def prefixOK (e b : ℕ) (sums : Sums) (small : ℕ → Bool) (chosen : ℕ) : List ℕ → Bool
  | [] => small chosen || dualOK e b sums chosen (hardDual e b sums.one chosen)
  | r :: rs =>
    small (Nat.lor chosen (maskOf (r :: rs))) ||
      (prefixOK e b sums small chosen rs &&
        (!compatible e b sums chosen r ||
          prefixOK e b sums small (Nat.lor chosen (bit r)) rs))

private theorem compatible_of_omission {e b chosen active r : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} (hD : Represents sums D) (hr : r < e)
    (hrT : active.testBit r = true) (hc : decode e chosen ⊆ decode e active)
    (hmiss : (b : ZMod e) ∉ D + insert 0 (decode e active) + insert 0 (decode e active)) :
    compatible e b sums chosen r = true := by
  have h₂ (q : ℕ) (hq : (q : ZMod e) ∈ insert 0 (decode e active)) :
      !(sums.one.testBit (complement e b (r + q))) = true := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    intro h
    have hcomp : complement e b (r + q) < e := Nat.mod_lt _ (NeZero.pos e)
    have hD' := (natCast_mem_decode hcomp).mpr h
    rw [hD.one, cast_complement (NeZero.pos e), Nat.cast_add] at hD'
    have hT : (r : ZMod e) ∈ insert 0 (decode e active) :=
      Finset.mem_insert_of_mem ((natCast_mem_decode hr).mpr hrT)
    apply hmiss
    exact Finset.mem_add.mpr ⟨_, Finset.add_mem_add hD' hT, _, hq, by abel⟩
  unfold compatible
  refine Bool.and_eq_true_iff.mpr ⟨h₂ r (Finset.mem_insert_of_mem ((natCast_mem_decode hr).mpr hrT)),
    List.all_eq_true.mpr ?_⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h₂ 0 (by simp)
  · apply h₂
    exact Finset.mem_insert_of_mem (hc ((natCast_mem_decode (lt_of_mem_labels hq)).mpr
      (List.mem_filter.mp hq).2))

/-- The recursive check covers every actual prefix contained in its pool. -/
private theorem prefixOK_sound {e b active : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hD : Represents sums D)
    (hw : QuarterPairWidths (b : ZMod e) D (decode e active) z μ)
    (hzero : (0 : ZMod e) ∉ decode e active)
    (hmiss : (b : ZMod e) ∉ D + insert 0 (decode e active) + insert 0 (decode e active))
    (small : ℕ → Bool) (hsmall : ∀ m, small m = widthOK e b sums m) :
    ∀ (pending : List ℕ) (chosen : ℕ), (∀ r ∈ pending, r < e) →
      decode e chosen ⊆ decode e active →
      (∀ r < e, active.testBit r = true → chosen.testBit r = true ∨ r ∈ pending) →
      prefixOK e b sums small chosen pending = true → ∑ r, μ r ≤ (e : ℝ) / 20 := by
  intro pending
  induction pending with
  | nil =>
    intro chosen _ hc hp hok
    have hsub (r : ℕ) (hr : r < e) (ha : active.testBit r = true) : chosen.testBit r = true :=
      (hp r hr ha).resolve_right (by simp)
    simp only [prefixOK, Bool.or_eq_true] at hok
    rcases hok with h | h
    · exact widthOK_sound hD hw hzero hsub (hsmall chosen ▸ h)
    · have hsame : decode e chosen = decode e active := le_antisymm hc (fun r hr =>
        mem_decode.mpr (hsub r.val r.val_lt (mem_decode.mp hr)))
      rw [← hsame] at hw
      exact dualOK_sound hD hw h
  | cons r rs ih =>
    intro chosen hrange hc hp hok
    have hr := hrange r List.mem_cons_self
    have hrs (q : ℕ) (hq : q ∈ rs) := hrange q (List.mem_cons_of_mem r hq)
    simp only [prefixOK, Bool.or_eq_true, Bool.and_eq_true] at hok
    rcases hok with h | ⟨hskip, hnext⟩
    · apply widthOK_sound hD hw hzero _ (hsmall _ ▸ h)
      intro q hq ha
      rw [nat_lor, Nat.testBit_or, Bool.or_eq_true]
      rcases hp q hq ha with hp | hp
      · exact Or.inl hp
      · right
        apply (natCast_mem_decode hq).mp
        rw [decode_maskOf _ hrange]
        exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp)
    · cases hbit : active.testBit r with
      | false =>
        refine ih chosen hrs hc (fun q hq ha => ?_) hskip
        rcases hp q hq ha with hchosen | hp
        · exact Or.inl hchosen
        · rcases List.mem_cons.mp hp with rfl | h
          · simp [hbit] at ha
          · exact Or.inr h
      | true =>
        have hcomp := compatible_of_omission hD hr hbit hc hmiss
        have htake := hnext.resolve_left (by simp [hcomp])
        refine ih (Nat.lor chosen (bit r)) hrs ?_ (fun q hq ha => ?_) htake
        · rw [decode_or, decode_bit hr]
          exact Finset.union_subset hc (Finset.singleton_subset_iff.mpr
            ((natCast_mem_decode hr).mpr hbit))
        · rcases hp q hq ha with hchosen | hp
          · exact Or.inl (by simp [Nat.testBit_or, hchosen])
          · rcases List.mem_cons.mp hp with rfl | h
            · exact Or.inl (by simp [Nat.testBit_or, bit_eq])
            · exact Or.inr h

/-- The complete prefix check for a fixed saturated tail. -/
def checkPrefixes (e b : ℕ) (sums : Sums) : Bool :=
  prefixOK e b sums (widthOK e b sums) 0 ((List.range' 1 (e - 1)).filter (compatible e b sums 0))

private theorem checkPrefixes_sound {e b : ℕ} [NeZero e] {sums : Sums}
    {D T : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hD : Represents sums D)
    (hT : (0 : ZMod e) ∉ T)
    (hmiss : (b : ZMod e) ∉ D + insert 0 T + insert 0 T)
    (hw : QuarterPairWidths (b : ZMod e) D T z μ)
    (hok : checkPrefixes e b sums = true) : ∑ r, μ r ≤ (e : ℝ) / 20 := by
  classical
  let mask := maskOf ((T.image ZMod.val).toList)
  have hlt (r : ℕ) (hr : r ∈ (T.image ZMod.val).toList) : r < e := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hr)
    exact r.val_lt
  have hmask : decode e mask = T := by
    rw [decode_maskOf _ hlt, Finset.toList_toFinset, Finset.image_image]
    simp only [Function.comp_def, ZMod.natCast_zmod_val, Finset.image_id']
  rw [← hmask] at hT hmiss hw
  have hchosen : decode e 0 ⊆ decode e mask := by simp [decode_zero]
  refine prefixOK_sound hD hw hT hmiss _ (fun _ => rfl) _ 0 ?_ hchosen ?_ hok
  · intro r hr
    have hrange : r ∈ List.range' 1 (e - 1) := (List.mem_filter.mp hr).1
    have h : r < 1 + (e - 1) := (List.mem_range'_1.mp hrange).2
    have he : 0 < e := NeZero.pos e
    omega
  · intro r hr hmem
    right
    have hr₀ : r ≠ 0 := fun h => by
      subst r
      exact hT (by simpa only [Nat.cast_zero] using (natCast_mem_decode (NeZero.pos e)).mpr hmem)
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩,
      compatible_of_omission hD hr hmem hchosen hmiss⟩

/-- Search only increasing supports whose fourfold sumset still omits the target. -/
def tailOK (e b size : ℕ) : ℕ → Sums → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, sums, start =>
    if rank e sums.one = size then checkPrefixes e b sums else
      (List.range' start (e - start)).all fun x =>
        (extend e sums x).four.testBit b || tailOK e b size fuel (extend e sums x) (x + 1)

private theorem tailOK_sound {e b size : ℕ} [NeZero e] (hb : b < e)
    {D T : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hcard : D.card = size)
    (hmiss : (b : ZMod e) ∉ power 4 D) (hT : (0 : ZMod e) ∉ T)
    (hmissT : (b : ZMod e) ∉ D + insert 0 T + insert 0 T)
    (hw : QuarterPairWidths (b : ZMod e) D T z μ) :
    ∀ (fuel : ℕ) (sums : Sums) (start : ℕ) (A : Finset (ZMod e)),
      tailOK e b size fuel sums start = true → Represents sums A →
      (∀ r ∈ A, r.val < start) → A ⊆ D → (∀ r ∈ D, r ∉ A → start ≤ r.val) →
      ∑ r, μ r ≤ (e : ℝ) / 20 := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro sums start A h
    simp [tailOK] at h
  | succ fuel ih =>
    intro sums start A h hA hlt hAD hstart
    have hAcard : A.card = rank e sums.one := by rw [← hA.one, card_decode]
    by_cases hr : rank e sums.one = size
    · have hAD' : A = D := Finset.eq_of_subset_of_card_le hAD (by rw [hcard, hAcard, hr])
      subst A
      exact checkPrefixes_sound hA hT hmissT hw (by simpa only [tailOK, ite_eq_left hr] using h)
    · simp only [tailOK, ite_eq_right hr] at h
      have hQ : (D.filter (· ∉ A)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
        have hDA : D ⊆ A := fun r hr => by simpa using hempty hr
        exact hr (by rw [← hAcard, le_antisymm (Finset.card_le_card hAD)
          (Finset.card_le_card hDA), hcard])
      obtain ⟨r, hrQ, hrmin⟩ := Finset.exists_min_image _ ZMod.val hQ
      obtain ⟨hrD, hrA⟩ := Finset.mem_filter.mp hrQ
      have hrl := hstart r hrD hrA
      have hrmem : r.val ∈ List.range' start (e - start) :=
        List.mem_range'_1.mpr ⟨hrl, by have := r.val_lt; omega⟩
      have hstep := List.all_eq_true.mp h r.val hrmem
      have hA' := hA.extend r.val_lt
      rw [ZMod.natCast_zmod_val] at hA'
      have hsub : insert r A ⊆ D := Finset.insert_subset_iff.mpr ⟨hrD, hAD⟩
      have hfour : (extend e sums r.val).four.testBit b = false := by
        by_contra hc
        have hm := (natCast_mem_decode hb).mpr (Bool.eq_true_of_not_eq_false hc)
        rw [hA'.four] at hm
        exact hmiss (power_mono hsub 4 hm)
      simp only [hfour, Bool.false_or] at hstep
      refine ih _ _ (insert r A) hstep hA' ?_ hsub ?_
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · omega
        · have := hlt q hq
          omega
      · intro q hqD hqA
        have hqA' : q ∉ A := fun h' => hqA (Finset.mem_insert_of_mem h')
        have hle := hrmin q (Finset.mem_filter.mpr ⟨hqD, hqA'⟩)
        have hne : r.val ≠ q.val := fun h' =>
          hqA (Finset.mem_insert.mpr (Or.inl (ZMod.val_injective e h').symm))
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hle hne)

/-- The normalized targets of the exceptional orders. -/
def comparisonCases : List (ℕ × ℕ) :=
  [(8, 4), (9, 3), (11, 1), (13, 1), (16, 4), (16, 8), (17, 1), (19, 1), (23, 1),
    (24, 12), (27, 3), (27, 9), (31, 1)]

private theorem mem_cases {e b : ℕ} (he : e ∈ quarterPairOrders) (hb : 0 < b) (hbe : b < e)
    (hbd : b ∣ e) (hg : Nat.gcd 420 e ∣ b) : (e, b) ∈ comparisonCases := by
  simp only [quarterPairOrders, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    interval_cases b <;> norm_num [comparisonCases] at *

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case8_4_checked : tailOK 8 4 (quarterPairRank 8 - 1) 8 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case9_3_checked : tailOK 9 3 (quarterPairRank 9 - 1) 9 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case11_1_checked : tailOK 11 1 (quarterPairRank 11 - 1) 11 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case13_1_checked : tailOK 13 1 (quarterPairRank 13 - 1) 13 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16_4_checked : tailOK 16 4 (quarterPairRank 16 - 1) 16 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case16_8_checked : tailOK 16 8 (quarterPairRank 16 - 1) 16 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case17_1_checked : tailOK 17 1 (quarterPairRank 17 - 1) 17 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case19_1_checked : tailOK 19 1 (quarterPairRank 19 - 1) 19 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case23_1_checked : tailOK 23 1 (quarterPairRank 23 - 1) 23 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case24_12_checked : tailOK 24 12 (quarterPairRank 24 - 1) 24 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27_3_checked : tailOK 27 3 (quarterPairRank 27 - 1) 27 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case27_9_checked : tailOK 27 9 (quarterPairRank 27 - 1) 27 rootSums 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem case31_1_checked : tailOK 31 1 (quarterPairRank 31 - 1) 31 rootSums 1 = true := by
  decide +kernel

/-- Replay the exceptional support and width comparisons using exact rational arithmetic. -/
theorem cases_checked : comparisonCases.all (fun (e, b) =>
    tailOK e b (quarterPairRank e - 1) e rootSums 1) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [comparisonCases, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case8_4_checked
  · exact case9_3_checked
  · exact case11_1_checked
  · exact case13_1_checked
  · exact case16_4_checked
  · exact case16_8_checked
  · exact case17_1_checked
  · exact case19_1_checked
  · exact case23_1_checked
  · exact case24_12_checked
  · exact case27_3_checked
  · exact case27_9_checked
  · exact case31_1_checked

/-- The finite comparison of every normalized tail and prefix support. -/
theorem comparison : QuarterPairComparison := by
  intro e b _ he hb hbe hbd hg D T hD hcard hmiss hT hmissT z μ hw
  have hok := List.all_eq_true.mp cases_checked (e, b) (mem_cases he hb hbe hbd hg)
  have hmiss' : (b : ZMod e) ∉ power 4 D := by rwa [power_four]
  refine tailOK_sound hbe hcard hmiss' hT hmissT hw e rootSums 1 {0}
    hok rootSums_represents (by simp) (Finset.singleton_subset_iff.mpr hD) ?_
  intro r _ hr
  rw [Finset.mem_singleton] at hr
  exact Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero r).mpr hr)

end Erdos361.Row1.QuarterPairReplay

namespace Erdos361.Row1

/-- The quarter-pair phase mass is at most two sevenths of a period. -/
theorem quarterPairPhaseCap : QuarterPairPhaseCap :=
  quarterPairPhaseCap_of_comparison QuarterPairReplay.comparison

end Erdos361.Row1
