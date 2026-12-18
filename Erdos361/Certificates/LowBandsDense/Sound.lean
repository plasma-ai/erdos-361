module

public import Erdos361.Certificates.LowBandsDense.Checker
public import Erdos361.Certificates.LowBandsDense.Levels
public import Erdos361.UpperBound.Outer.LowBands.Packing
import Erdos361.Certificates.Dense.Sound
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Soundness of the packing-LP checker

`topCap_of_check` and `shiftedCap_of_check`: if the kernel check of an order `d`, target `b`
and arity `k` passes, then the label masses of every support with aperiodic `k`-fold sums
(missing `b` in the top family, missing `b - 2r` for a label `r` in the shifted family) that
satisfy the packing rows are at most `d` times the cap.

The proof has three parts. The masks of `reach` hold exactly the residues of sums of at most
`k` labels, so the support of the masses, as an increasing list of nonzero labels, is one of
the enumerated supports, and its LPs are checked. Every set of dense labels is one of
`subsets`. Each branch certificate then applies: a strict row contradicts the dense
half-masses, and a dual bounds the masses less the dense half-masses by `sum_le_of_dual_finset`.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense

open Erdos361

/-- `y` is a sum of at most `k` labels of `A`. -/
def WordSum {d : ℕ} (A : Finset (ZMod d)) (k : ℕ) (y : ZMod d) : Prop :=
  ∃ w : List (ZMod d), w.length ≤ k ∧ (∀ r ∈ w, r ∈ A) ∧ w.sum = y

/-- A support of arity `k`: it contains zero, `k (|A| - 1) + 2 ≤ d`, and its sums of at most
`k` labels are aperiodic. -/
structure Support (d k : ℕ) (A : Finset (ZMod d)) : Prop where
  /-- Zero is a label. -/
  zero_mem : 0 ∈ A
  /-- The size bound of an aperiodic sum missing a target. -/
  card : k * (A.card - 1) + 2 ≤ d
  /-- Only zero translates the sums into themselves. -/
  aperiodic : ∀ g : ZMod d, (∀ y, WordSum A k y → WordSum A k (g + y)) → g = 0

/-- **Top cap.** Masses with the packing rows of a support whose sums miss the target are at
most `d` times the cap. -/
def TopCap (d b k : ℕ) [NeZero d] (t cap : ℝ) : Prop :=
  ∀ A : Finset (ZMod d), Support d k A → ¬ WordSum A k (b : ZMod d) →
    ∀ μ : ZMod d → ℝ, PackingRows d A b t μ → ∑ r, μ r ≤ d * cap

/-- **Shifted cap.** Masses with the packing rows of a support, and with the shifted rows of a
tail at height `2 t` at the double of a label `r` whose shift `b - 2r` the sums miss, are at
most `d` times the cap. -/
def ShiftedCap (d b k : ℕ) [NeZero d] (t cap : ℝ) : Prop :=
  ∀ A : Finset (ZMod d), Support d k A → ∀ r ∈ A, ¬ WordSum A k ((b : ZMod d) - (r + r)) →
    ∀ μ : ZMod d → ℝ, PackingRows d A b t μ → ShiftedRows d A b t μ (r + r) (2 * t) →
      ∑ r, μ r ≤ d * cap

namespace Kernel

open Dense.Kernel (mem count sum next mem_iff count_eq sum_eq next_le)

/-! ## Masks -/

/-- The bits of a mask are below `d`. -/
def Low (d R : ℕ) : Prop := ∀ j, R.testBit j = true → j < d

/-- The bits of `full d` are the residues below `d`. -/
theorem testBit_full (d j : ℕ) : (full d).testBit j = decide (j < d) := by
  show (1 <<< d - 1).testBit j = _
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.testBit_two_pow_sub_one d j

/-- The bits of a rotation: residue `j < d` comes from `j - a` modulo `d`. -/
theorem testBit_rotate {d x a : ℕ} (hx : Low d x) (ha : a < d) (j : ℕ) :
    (rotate d x a).testBit j = (decide (j < d) && x.testBit ((j + d - a) % d)) := by
  have hlow (i : ℕ) (hi : d ≤ i) : x.testBit i = false := by
    cases h : x.testBit i
    · rfl
    · exact absurd (hx i h) (by omega)
  show ((x <<< a ||| x >>> (d - a)) &&& full d).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    testBit_full]
  by_cases hj : j < d
  · by_cases hja : a ≤ j
    · have hmod : (j + d - a) % d = j - a := by
        rw [show j + d - a = j - a + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hlow (d - a + j) (by omega)]
      simp [hj, hja]
    · have hmod : (j + d - a) % d = d - a + j := by
        rw [show j + d - a = d - a + j by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      simp [hj, hja]
  · simp [hj]

/-- A rotation has its bits below `d`. -/
theorem low_rotate (d x a : ℕ) : Low d (rotate d x a) := by
  intro j hj
  have h : ((x <<< a ||| x >>> (d - a)) &&& full d).testBit j = true := hj
  rw [Nat.testBit_and, testBit_full, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- The bits of a step are those of the mask and of its rotations by the labels. -/
theorem testBit_step (d : ℕ) (E : List ℕ) (R j : ℕ) :
    (step d E R).testBit j = (R.testBit j || E.any fun a => (rotate d R a).testBit j) := by
  induction E with
  | nil => simp [step]
  | cons a E ih =>
    show (rotate d R a ||| step d E R).testBit j = _
    rw [Nat.testBit_or, ih, List.any_cons]
    cases R.testBit j <;> cases (rotate d R a).testBit j <;> simp

/-- The bits of `reach` are below `d`. -/
theorem low_reach {d : ℕ} (hd : 0 < d) (E : List ℕ) : ∀ j, Low d (reach d E j)
  | 0 => fun i hi => by
    have : (2 ^ 0).testBit i = true := hi
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at this
    omega
  | j + 1 => fun i hi => by
    rw [reach, testBit_step, Bool.or_eq_true, List.any_eq_true] at hi
    rcases hi with hi | ⟨a, -, ha⟩
    · exact low_reach hd E j i hi
    · exact low_rotate d _ a i ha

/-- **Reached residues.** A residue is reached in `j` steps exactly when it is the residue of a
sum of at most `j` labels of `E`. -/
theorem testBit_reach {d : ℕ} (hd : 0 < d) {E : List ℕ} (hE : ∀ a ∈ E, a < d) :
    ∀ (j x : ℕ), (reach d E j).testBit x = true ↔
      x < d ∧ ∃ w : List ℕ, w.length ≤ j ∧ (∀ a ∈ w, a ∈ E) ∧ w.sum % d = x
  | 0, x => by
    have : (reach d E 0).testBit x = (2 ^ 0).testBit x := rfl
    rw [this, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨hd, [], by simp, by simp, by simp⟩
    · rintro ⟨-, w, hw, -, hsum⟩
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)] at hsum
      simpa using hsum
  | j + 1, x => by
    have hlow := low_reach hd E j
    rw [reach, testBit_step, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (hR | ⟨a, ha, hrot⟩)
      · obtain ⟨hx, w, hw, hwE, hsum⟩ := (testBit_reach hd hE j x).mp hR
        exact ⟨hx, w, by omega, hwE, hsum⟩
      · rw [testBit_rotate hlow (hE a ha), Bool.and_eq_true, decide_eq_true_eq] at hrot
        obtain ⟨hx, hR⟩ := hrot
        obtain ⟨-, w, hw, hwE, hsum⟩ := (testBit_reach hd hE j _).mp hR
        refine ⟨hx, a :: w, by simp; omega, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ha
          · exact hwE y hy
        · have hw' : (w.sum : ZMod d) = ((x + d - a : ℕ) : ZMod d) :=
            (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hsum
          have hcast : (((a :: w).sum : ℕ) : ZMod d) = (x : ZMod d) := by
            rw [List.sum_cons, Nat.cast_add, hw', Nat.cast_sub (by have := hE a ha; omega)]
            push_cast
            rw [ZMod.natCast_self]
            ring
          have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
          rwa [Nat.mod_eq_of_lt hx] at this
    · rintro ⟨hx, w, hw, hwE, hsum⟩
      rcases w with _ | ⟨a, w⟩
      · left
        exact (testBit_reach hd hE j x).mpr ⟨hx, [], by simp, by simp, hsum⟩
      · right
        have ha := hwE a (by simp)
        refine ⟨a, ha, ?_⟩
        rw [testBit_rotate hlow (hE a ha), Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hx, (testBit_reach hd hE j _).mpr ⟨Nat.mod_lt _ hd, w, by simp at hw; omega,
          fun y hy => hwE y (by simp [hy]), ?_⟩⟩
        apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
        have hcast : ((a + w.sum : ℕ) : ZMod d) = (x : ZMod d) := by
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx]
          simpa using hsum
        rw [Nat.cast_sub (by have := hE a ha; omega)]
        push_cast at hcast ⊢
        rw [ZMod.natCast_self, ← hcast]
        ring

/-! ## Enumeration -/

/-- `supports` lists every later level within its fuel. -/
theorem level_subset_supports (d b k : ℕ) (top : Bool) :
    ∀ (fuel j i : ℕ), i ≤ fuel → ∀ E ∈ level d b k top (j + i),
      E ∈ supports d b k top fuel (level d b k top j)
  | 0, j, i, hi, E, hE => by
    obtain rfl : i = 0 := by omega
    simpa [supports] using hE
  | fuel + 1, j, i, hi, E, hE => by
    rw [supports, List.mem_append]
    rcases i with _ | i
    · exact Or.inl hE
    · right
      exact level_subset_supports d b k top fuel (j + 1) i (by omega) E
        (by rw [show j + 1 + i = j + (i + 1) by omega]; exact hE)

/-- An increasing list of labels whose every prefix may grow by its next label is in its level. -/
theorem mem_level {d b k : ℕ} {top : Bool} :
    ∀ E : List ℕ, E.Pairwise (· < ·) → (∀ x ∈ E, 0 < x ∧ x < d) →
      (∀ P r Q, E = P ++ r :: Q → extendsOK d b k top P r = true) → E ∈ level d b k top E.length := by
  intro E
  induction E using List.reverseRecOn with
  | nil => intro _ _ _; simp [level]
  | append_singleton E r ih =>
    intro hsorted hrange hok
    rw [List.pairwise_append] at hsorted
    have hlt : ∀ x ∈ E, x < r := fun x hx => hsorted.2.2 x hx r (by simp)
    have hr := hrange r (by simp)
    have hE := ih hsorted.1 (fun x hx => hrange x (by simp [hx])) fun P s Q hPQ =>
      hok P s (Q ++ [r]) (by rw [hPQ]; simp)
    rw [List.length_append, List.length_singleton, level, List.mem_flatMap]
    refine ⟨E, hE, List.mem_filterMap.mpr ⟨r, ?_, ?_⟩⟩
    · have := next_le hr.1 hlt
      rw [List.mem_range'_1]
      constructor
      · exact this
      · show r < next E + (d - next E)
        omega
    · rw [hok E r [] (by simp), Bool.cond_true]

/-- Every sublist chosen by a test is one of `subsets`. -/
theorem filter_mem_subsets (p : ℕ → Bool) : ∀ l : List ℕ, l.filter p ∈ subsets l
  | [] => by simp [subsets]
  | a :: l => by
    rw [subsets, List.mem_append, List.filter_cons]
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte]
      exact Or.inr (List.mem_map.mpr ⟨_, filter_mem_subsets p l, rfl⟩)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact Or.inl (filter_mem_subsets p l)

/-- A passing check of all LPs checks the branches of each listed LP. -/
theorem branchesOK_of_checkAll {d b tn td cn cd : ℕ} :
    ∀ {ps : List (List ℕ × Option ℕ)} {certs : List (List Branch)},
      checkAll d b tn td cn cd ps certs = true → ∀ p ∈ ps, ∃ brs,
        branchesOK d b tn td cn cd (0 :: p.1) p.2 (subsets (0 :: p.1)) brs = true
  | [], _, _, p, hp => absurd hp (List.not_mem_nil)
  | (E, c) :: ps, [], h, _, _ => by simp [checkAll] at h
  | (E, c) :: ps, brs :: rest, h, p, hp => by
    rw [checkAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨brs, h.1⟩
    · exact branchesOK_of_checkAll h.2 p hp

/-- A passing branch list passes each listed branch. -/
theorem branchOK_of_branchesOK {d b tn td cn cd : ℕ} {A : List ℕ} {c : Option ℕ} :
    ∀ {Ds : List (List ℕ)} {brs : List Branch},
      branchesOK d b tn td cn cd A c Ds brs = true → ∀ D ∈ Ds, ∃ br,
        branchOK d b tn td cn cd A D c br = true
  | [], _, _, D, hD => absurd hD (List.not_mem_nil)
  | _ :: _, [], h, _, _ => by simp [branchesOK] at h
  | D' :: Ds, br :: brs, h, D, hD => by
    rw [branchesOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hD with rfl | hD
    · exact ⟨br, h.1⟩
    · exact branchOK_of_branchesOK h.2 D hD

/-! ## Rows -/

/-- The coefficient of a row. -/
theorem coef_eq (row : Row) (r : ℕ) :
    coef row r = row.word.count r + if r = row.label then row.mult else 0 := by
  simp only [coef, count_eq, cond_beq]
  rfl

/-- A row weighs the masses of its labels by its coefficients. -/
theorem sum_coef_mul (F : Finset ℕ) (row : Row) (f : ℕ → ℝ) (hw : ∀ r ∈ row.word, r ∈ F)
    (hl : row.mult = 0 ∨ row.label ∈ F) :
    ∑ r ∈ F, (coef row r : ℝ) * f r = (row.word.map f).sum + row.mult * f row.label := by
  classical
  simp only [coef_eq, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_list_map_count]
    simp_rw [nsmul_eq_mul]
    exact (Finset.sum_subset (fun r hr => hw r (List.mem_toFinset.mp hr)) fun r _ hr => by
      rw [List.count_eq_zero.mpr (fun h => hr (List.mem_toFinset.mpr h))]
      simp).symm
  · simp only [Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq']
    rcases hl with h | h <;> simp [h]

/-- The weighted sum of a row quantity. -/
theorem cast_weighted (f : Row → ℕ) (rows : List (Row × ℕ)) :
    (weighted f rows : ℝ) = (rows.map fun p => (p.2 : ℝ) * f p.1).sum := by
  induction rows with
  | nil => simp [weighted]
  | cons p ps ih =>
    show ((p.2 * f p.1 + weighted f ps : ℕ) : ℝ) = _
    rw [List.map_cons, List.sum_cons, ← ih]
    push_cast
    ring

/-- The denominator form of a weighted bound. -/
theorem sum_map_div (rows : List (Row × ℕ)) (scale T : ℝ) (x y z : Row → ℝ) :
    (rows.map fun p => (p.2 : ℝ) / scale * (T * (x p.1 - y p.1) - z p.1)).sum =
      (T * (rows.map fun p => (p.2 : ℝ) * x p.1).sum - T * (rows.map fun p => (p.2 : ℝ) * y p.1).sum
        - (rows.map fun p => (p.2 : ℝ) * z p.1).sum) / scale := by
  induction rows with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- The load of a weighted row list on a label. -/
theorem sum_map_load (rows : List (Row × ℕ)) (scale : ℝ) (g : Row → ℝ) :
    (rows.map fun p => (p.2 : ℝ) / scale * g p.1).sum =
      (rows.map fun p => (p.2 : ℝ) * g p.1).sum / scale := by
  induction rows with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

end Kernel

/-! ## Supports as lists -/

section Support

variable {d : ℕ} [NeZero d]

/-- The increasing list of the nonzero labels of a set of residues. -/
noncomputable def labelList (A : Finset (ZMod d)) : List ℕ :=
  ((A.erase 0).image ZMod.val).sort (· ≤ ·)

omit [NeZero d] in
theorem mem_labelList {A : Finset (ZMod d)} {a : ℕ} :
    a ∈ labelList A ↔ ∃ r ∈ A, r ≠ 0 ∧ r.val = a := by
  simp only [labelList, Finset.mem_sort, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨r, ⟨hr0, hr⟩, rfl⟩
    exact ⟨r, hr, hr0, rfl⟩
  · rintro ⟨r, hr, hr0, rfl⟩
    exact ⟨r, ⟨hr0, hr⟩, rfl⟩

theorem labelList_range {A : Finset (ZMod d)} {a : ℕ} (ha : a ∈ labelList A) : 0 < a ∧ a < d := by
  obtain ⟨r, -, hr0, rfl⟩ := mem_labelList.mp ha
  exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero r).mpr hr0), ZMod.val_lt r⟩

omit [NeZero d] in
theorem labelList_pairwise (A : Finset (ZMod d)) : (labelList A).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

theorem labelList_length {A : Finset (ZMod d)} (h0 : 0 ∈ A) : (labelList A).length + 1 = A.card := by
  rw [labelList, Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective d),
    Finset.card_erase_of_mem h0]
  have : 0 < A.card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

/-- A residue is a label exactly when its value is zero or a nonzero label. -/
theorem mem_iff_val {A : Finset (ZMod d)} (h0 : 0 ∈ A) (y : ZMod d) :
    y ∈ A ↔ y.val ∈ 0 :: labelList A := by
  rw [List.mem_cons, mem_labelList]
  constructor
  · intro hy
    by_cases hy0 : y = 0
    · left
      rw [hy0, ZMod.val_zero]
    · exact Or.inr ⟨y, hy, hy0, rfl⟩
  · rintro (hy | ⟨r, hr, -, hry⟩)
    · rw [(ZMod.val_eq_zero y).mp hy]
      exact h0
    · rwa [← ZMod.val_injective d hry]

/-- The labels of the list are labels of the set, below `d`. -/
theorem cast_mem {A : Finset (ZMod d)} (h0 : 0 ∈ A) {a : ℕ} (ha : a ∈ 0 :: labelList A) :
    (a : ZMod d) ∈ A ∧ a < d := by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨by simpa using h0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  · obtain ⟨r, hr, -, rfl⟩ := mem_labelList.mp ha
    exact ⟨by rwa [ZMod.natCast_zmod_val], ZMod.val_lt r⟩

omit [NeZero d] in
theorem sum_filter_ne_zero (w : List (ZMod d)) : (w.filter (· ≠ 0)).sum = w.sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.filter_cons]
    split <;> simp_all

/-- Sums of labels of the set are the sums of nonzero labels of the list. -/
theorem wordSum_iff {A : Finset (ZMod d)} (h0 : 0 ∈ A) {k : ℕ} {y : ZMod d} :
    WordSum A k y ↔
      ∃ w : List ℕ, w.length ≤ k ∧ (∀ a ∈ w, a ∈ labelList A) ∧ (w.sum : ZMod d) = y := by
  constructor
  · rintro ⟨w, hw, hwA, rfl⟩
    refine ⟨(w.filter (· ≠ 0)).map ZMod.val, ?_, ?_, ?_⟩
    · rw [List.length_map]
      exact (List.length_filter_le _ _).trans hw
    · intro a ha
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hrw, hr0⟩ := List.mem_filter.mp hr
      exact mem_labelList.mpr ⟨r, hwA r hrw, by simpa using hr0, rfl⟩
    · rw [Nat.cast_list_sum, List.map_map]
      conv_rhs => rw [← sum_filter_ne_zero w]
      congr 1
      conv_rhs => rw [← List.map_id (w.filter (· ≠ 0))]
      exact List.map_congr_left fun r _ => ZMod.natCast_zmod_val r
  · rintro ⟨w, hw, hwE, rfl⟩
    refine ⟨w.map (Nat.cast : ℕ → ZMod d), by simpa using hw, ?_, by rw [Nat.cast_list_sum]⟩
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact (cast_mem h0 (List.mem_cons_of_mem 0 (hwE a ha))).1

omit [NeZero d] in
/-- A residue `x < d` is the residue of `n` when their casts agree. -/
theorem mod_eq_of_cast {n x : ℕ} (hx : x < d) (h : (n : ZMod d) = (x : ZMod d)) : n % d = x := by
  have := (ZMod.natCast_eq_natCast_iff' n x d).mp h
  rwa [Nat.mod_eq_of_lt hx] at this

end Support


/-! ## Branches -/

section Branch

open Kernel
open Dense.Kernel (mem mem_iff sum sum_eq)

variable {d : ℕ} [NeZero d] {A : Finset (ZMod d)} {b : ℕ} {μ : ZMod d → ℝ} {T : ℝ}

/-- The cast of a word of labels of the list. -/
theorem word_facts (h0 : 0 ∈ A) {w : List ℕ} (hw : wordOK (0 :: labelList A) w = true) :
    (∀ r ∈ w, r ∈ 0 :: labelList A) ∧ (∀ y ∈ w.map (Nat.cast : ℕ → ZMod d), y ∈ A) := by
  have hmem : ∀ r ∈ w, r ∈ 0 :: labelList A := fun r hr =>
    (mem_iff r _).mp (List.all_eq_true.mp hw r hr)
  refine ⟨hmem, fun y hy => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  exact (cast_mem h0 (hmem r hr)).1

/-- **Row bound.** A valid row holds for masses with the packing rows, where the dense labels
have mass above `T` and the others at most `T`. -/
theorem row_le (h0 : 0 ∈ A) {D : List ℕ} {c : Option ℕ}
    (hrows : PackingRows d A b (2 * T) μ)
    (hshift : ∀ s, c = some s → ShiftedRows d A b (2 * T) μ (s : ZMod d) (2 * (2 * T)))
    (hdense : ∀ r ∈ D, T < μ (r : ℕ)) (hsparse : ∀ r ∈ 0 :: labelList A, r ∉ D → μ (r : ℕ) ≤ T)
    {row : Row} (hv : valid d b (0 :: labelList A) D c row = true) :
    (row.word.map fun r : ℕ => μ r).sum + row.mult * μ row.label ≤
      T * alpha row D - beta row := by
  obtain ⟨kind, label, mult, word⟩ := row
  have hcastw (w : List ℕ) : (w.map (Nat.cast : ℕ → ZMod d)).sum = (w.sum : ZMod d) := by
    rw [Nat.cast_list_sum]
  have hmapw (w : List ℕ) :
      ((w.map (Nat.cast : ℕ → ZMod d)).map μ).sum = (w.map fun r : ℕ => μ r).sum := by
    rw [List.map_map]
    rfl
  have hmodb {n : ℕ} (h : n % d = b) : (n : ZMod d) = (b : ZMod d) := by
    rw [← h, ZMod.natCast_mod]
  rcases kind with _ | _ | _ | _ | _ | kind
  · -- A box.
    simp only [valid, Bool.and_eq_true, Nat.beq_eq, List.isEmpty_iff] at hv
    obtain ⟨⟨rfl, rfl⟩, hl⟩ := hv
    have hl := (mem_iff _ _).mp hl
    change 0 + ((1 : ℕ) : ℝ) * μ label ≤ T * ((cond (mem label D) 2 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)
    by_cases hD : label ∈ D
    · rw [(mem_iff _ _).mpr hD]
      have := hrows.le label
      simp only [Bool.cond_true]
      push_cast
      linarith
    · rw [show mem label D = false from Bool.eq_false_iff.mpr fun h => hD ((mem_iff _ _).mp h)]
      simp only [Bool.cond_false]
      push_cast
      linarith [hsparse label hl hD]
  · -- A closure word.
    simp only [valid, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', Nat.blt_eq] at hv
    obtain ⟨⟨⟨rfl, hw⟩, hlen⟩, hout⟩ := hv
    obtain ⟨-, hwA⟩ := word_facts h0 hw
    have hnot : (word.map (Nat.cast : ℕ → ZMod d)).sum ∉ A := by
      intro hin
      rw [hcastw, mem_iff_val h0, ZMod.val_natCast, ← sum_eq] at hin
      have hmem : mem (Nat.mod (sum word) d) (0 :: labelList A) = true := (mem_iff _ _).mpr hin
      rw [hmem] at hout
      exact Bool.false_ne_true hout.symm
    have h := hrows.closure _ hwA hnot
    rw [hmapw, List.length_map] at h
    change (word.map fun r : ℕ => μ r).sum + ((0 : ℕ) : ℝ) * μ label ≤
      T * ((2 * (word.length - 1) : ℕ) : ℝ) - ((0 : ℕ) : ℝ)
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ word.length by omega)]
    push_cast
    linarith
  · -- A word beside a dense zero label.
    simp only [valid, Bool.and_eq_true, Nat.beq_eq] at hv
    obtain ⟨⟨⟨⟨rfl, rfl⟩, h0D⟩, hw⟩, hb⟩ := hv
    obtain ⟨-, hwA⟩ := word_facts h0 hw
    have hz := hdense 0 ((mem_iff _ _).mp h0D)
    rw [Nat.cast_zero] at hz
    have hb' : sum word % d = b := hb
    rw [sum_eq] at hb'
    have h := hrows.zero (by linarith) _ hwA (by rw [hcastw, hmodb hb'])
    rw [hmapw, List.length_map] at h
    change (word.map fun r : ℕ => μ r).sum + ((2 : ℕ) : ℝ) * μ ((0 : ℕ) : ZMod d) ≤
      T * ((2 * (word.length + 2) : ℕ) : ℝ) - ((1 : ℕ) : ℝ)
    rw [Nat.cast_zero]
    push_cast
    linarith
  · -- A word with at least three copies of a dense label.
    simp only [valid, Bool.and_eq_true, Nat.ble_eq] at hv
    obtain ⟨⟨⟨hlD, hm⟩, hw⟩, hb⟩ := hv
    obtain ⟨-, hwA⟩ := word_facts h0 hw
    have hl := hdense label ((mem_iff _ _).mp hlD)
    have hb' : (mult * label + sum word) % d = b := Nat.eq_of_beq_eq_true hb
    rw [sum_eq] at hb'
    have hsum : mult • (label : ZMod d) + (word.map (Nat.cast : ℕ → ZMod d)).sum = b := by
      rw [hcastw, nsmul_eq_mul, ← hmodb hb']
      push_cast
      ring
    have h := hrows.lev _ (by linarith) mult hm _ hwA hsum
    rw [hmapw, List.length_map] at h
    change (word.map fun r : ℕ => μ r).sum + (mult : ℝ) * μ label ≤
      T * ((2 * (mult + word.length) : ℕ) : ℝ) - ((1 : ℕ) : ℝ)
    push_cast
    linarith
  · -- A shifted word.
    simp only [valid, Bool.and_eq_true, Nat.beq_eq] at hv
    obtain ⟨⟨rfl, hw⟩, hc⟩ := hv
    obtain ⟨-, hwA⟩ := word_facts h0 hw
    rcases c with _ | s
    · exact absurd hc Bool.false_ne_true
    have hc' : (s + sum word) % d = b := Nat.eq_of_beq_eq_true hc
    rw [sum_eq] at hc'
    have h := hshift s rfl _ hwA (by rw [hcastw, ← hmodb hc']; push_cast; ring)
    rw [hmapw, List.length_map] at h
    change (word.map fun r : ℕ => μ r).sum + ((0 : ℕ) : ℝ) * μ label ≤
      T * ((2 * (word.length + 2) : ℕ) : ℝ) - ((1 : ℕ) : ℝ)
    push_cast
    linarith
  · simp [valid] at hv

omit [NeZero d] in
/-- A valid row uses labels of the support, with its extra coefficient on a label of the
support. -/
theorem valid_mem {An D : List ℕ} {c : Option ℕ} (hDAn : ∀ r ∈ D, r ∈ An) {row : Row}
    (hv : valid d b An D c row = true) :
    (∀ r ∈ row.word, r ∈ An) ∧ (row.mult = 0 ∨ row.label ∈ An) := by
  obtain ⟨kind, label, mult, word⟩ := row
  have hw (h : wordOK An word = true) : ∀ r ∈ word, r ∈ An := fun r hr =>
    (mem_iff r _).mp (List.all_eq_true.mp h r hr)
  rcases kind with _ | _ | _ | _ | _ | kind
  · simp only [valid, Bool.and_eq_true, Nat.beq_eq, List.isEmpty_iff] at hv
    obtain ⟨⟨-, rfl⟩, hl⟩ := hv
    exact ⟨by simp, Or.inr ((mem_iff _ _).mp hl)⟩
  · simp only [valid, Bool.and_eq_true, Nat.beq_eq] at hv
    exact ⟨hw hv.1.1.2, Or.inl hv.1.1.1⟩
  · simp only [valid, Bool.and_eq_true, Nat.beq_eq] at hv
    obtain ⟨⟨⟨⟨rfl, -⟩, h0D⟩, hwo⟩, -⟩ := hv
    exact ⟨hw hwo, Or.inr (hDAn 0 ((mem_iff _ _).mp h0D))⟩
  · simp only [valid, Bool.and_eq_true] at hv
    exact ⟨hw hv.1.2, Or.inr (hDAn _ ((mem_iff _ _).mp hv.1.1.1))⟩
  · simp only [valid, Bool.and_eq_true, Nat.beq_eq] at hv
    exact ⟨hw hv.1.2, Or.inl hv.1.1⟩
  · simp [valid] at hv

/-- **Branch soundness.** A passing branch certificate at the set of dense labels bounds the
masses of the labels of the list by `d` times the cap. -/
theorem branch_sound (h0 : 0 ∈ A) {tn td cn cd : ℕ} (htd : 0 < td) (hcd : 0 < cd)
    (hrows : PackingRows d A b (2 * ((tn : ℝ) / td)) μ) {c : Option ℕ}
    (hshift : ∀ s, c = some s →
      ShiftedRows d A b (2 * ((tn : ℝ) / td)) μ (s : ZMod d) (2 * (2 * ((tn : ℝ) / td))))
    {br : Branch}
    (hbr : branchOK d b tn td cn cd (0 :: labelList A)
      ((0 :: labelList A).filter fun r : ℕ => decide ((tn : ℝ) / td < μ r)) c br = true) :
    ∑ r ∈ (0 :: labelList A).toFinset, μ r ≤ d * ((cn : ℝ) / cd) := by
  classical
  set T : ℝ := (tn : ℝ) / td with hT
  set An := 0 :: labelList A with hAn
  set D := An.filter fun r : ℕ => decide (T < μ r) with hD
  have htdR : (0 : ℝ) < td := by exact_mod_cast htd
  have hcdR : (0 : ℝ) < cd := by exact_mod_cast hcd
  have hT0 : 0 ≤ T := by positivity
  have hdense : ∀ r ∈ D, T < μ (r : ℕ) := fun r hr => by
    simpa using (List.mem_filter.mp hr).2
  have hsparse : ∀ r ∈ An, r ∉ D → μ (r : ℕ) ≤ T := fun r hr hrD => by
    by_contra h
    exact hrD (List.mem_filter.mpr ⟨hr, by simpa using lt_of_not_ge h⟩)
  have hDAn : ∀ r ∈ D, r ∈ An := fun r hr => (List.mem_filter.mp hr).1
  have hAnodup : An.Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => (labelList_range h).1.ne' rfl, ?_⟩
    exact (labelList_pairwise A).imp fun h => h.ne
  have hDnodup : D.Nodup := hAnodup.filter _
  set F := An.toFinset with hF
  have hFD : F.filter (· ∈ D) = D.toFinset := by
    ext r
    simp only [Finset.mem_filter, List.mem_toFinset, F]
    exact ⟨fun h => h.2, fun h => ⟨hDAn r h, h⟩⟩
  let m (r : ℕ) : ℝ := μ r - T * if r ∈ D then 1 else 0
  have hm : ∀ r ∈ F, 0 ≤ m r := fun r _ => by
    by_cases hr : r ∈ D
    · simp only [m, hr, ite_true, mul_one]
      linarith [hdense r hr]
    · simp only [m, hr, ite_false, mul_zero, sub_zero]
      exact hrows.nonneg _
  have hdensesum (row : Row) :
      ∑ r ∈ F, (coef row r : ℝ) * (if r ∈ D then 1 else 0) = denseCoef row D := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, hFD, List.sum_toFinset _ hDnodup, denseCoef, sum_eq,
      Nat.cast_list_sum, List.map_map]
    rfl
  have hsplit (row : Row) :
      ∑ r ∈ F, (coef row r : ℝ) * m r =
        ∑ r ∈ F, (coef row r : ℝ) * μ r - T * denseCoef row D := by
    rw [← hdensesum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [m]
    ring
  have hrowsum (row : Row) (hv : valid d b An D c row = true) :
      ∑ r ∈ F, (coef row r : ℝ) * μ r =
        (row.word.map fun r : ℕ => μ r).sum + row.mult * μ row.label := by
    obtain ⟨hw, hl⟩ := valid_mem hDAn hv
    exact sum_coef_mul F row _ (fun r hr => List.mem_toFinset.mpr (hw r hr))
      (hl.imp_right List.mem_toFinset.mpr)
  have hrowle (row : Row) (hv : valid d b An D c row = true) :
      ∑ r ∈ F, (coef row r : ℝ) * m r ≤ T * ((alpha row D : ℝ) - denseCoef row D) - beta row := by
    rw [hsplit, hrowsum row hv]
    have := row_le h0 hrows hshift hdense hsparse hv
    linarith
  have hscaled (x y z : ℝ) : (T * x - z - T * y) * td = tn * x - td * z - tn * y := by
    rw [hT]
    field_simp
  cases br with
  | strict row =>
    simp only [branchOK, strictOK, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq,
      List.any_eq_true] at hbr
    obtain ⟨hv, hineq⟩ := hbr
    have hle := hrowle row hv
    exfalso
    rcases hineq with hlt | ⟨hle', r0, hr0D, hr0⟩
    · have hreal : (tn : ℝ) * alpha row D < tn * denseCoef row D + td * beta row := by
        exact_mod_cast hlt
      have hneg : (T * alpha row D - beta row - T * denseCoef row D) * td < 0 := by
        rw [hscaled]
        linarith
      have := neg_of_mul_neg_left hneg htdR.le
      have hnonneg : 0 ≤ ∑ r ∈ F, (coef row r : ℝ) * m r :=
        Finset.sum_nonneg fun r hr => mul_nonneg (Nat.cast_nonneg _) (hm r hr)
      linarith
    · have hreal : (tn : ℝ) * alpha row D ≤ tn * denseCoef row D + td * beta row := by
        exact_mod_cast hle'
      have hnp : (T * alpha row D - beta row - T * denseCoef row D) * td ≤ 0 := by
        rw [hscaled]
        linarith
      have := nonpos_of_mul_nonpos_left hnp htdR
      have hr0' : 0 < (coef row r0 : ℝ) * m r0 := by
        refine mul_pos (by exact_mod_cast hr0) ?_
        simp only [m, hr0D, ite_true, mul_one]
        linarith [hdense r0 hr0D]
      have hpos : 0 < ∑ r ∈ F, (coef row r : ℝ) * m r :=
        Finset.sum_pos' (fun r hr => mul_nonneg (Nat.cast_nonneg _) (hm r hr))
          ⟨r0, List.mem_toFinset.mpr (hDAn r0 hr0D), hr0'⟩
      linarith
  | dual scale rows =>
    simp only [branchOK, dualOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true]
      at hbr
    obtain ⟨⟨⟨hscale, hvalid⟩, hload⟩, hval⟩ := hbr
    have hscaleR : (0 : ℝ) < scale := by exact_mod_cast hscale
    have hdual := sum_le_of_dual_finset rows F (fun p => (p.2 : ℝ) / scale)
      (fun p r => (coef p.1 r : ℝ))
      (fun p => T * ((alpha p.1 D : ℝ) - denseCoef p.1 D) - beta p.1) m hm
      (fun p _ => by positivity) (fun p hp => hrowle p.1 (hvalid p hp)) (fun r hr => by
        rw [sum_map_load rows scale (fun row => (coef row r : ℝ)), le_div_iff₀ hscaleR, one_mul,
          ← cast_weighted (fun row => coef row r)]
        exact_mod_cast hload r (List.mem_toFinset.mp hr))
    rw [sum_map_div rows scale T (fun row => (alpha row D : ℝ)) (fun row => (denseCoef row D : ℝ))
      (fun row => (beta row : ℝ)), ← cast_weighted (alpha · D), ← cast_weighted (denseCoef · D),
      ← cast_weighted beta] at hdual
    have hcard : ∑ r ∈ F, (if r ∈ D then (1 : ℝ) else 0) = D.length := by
      rw [← Finset.sum_filter, hFD, Finset.sum_const, nsmul_eq_mul, mul_one,
        List.toFinset_card_of_nodup hDnodup]
    have hmsum : ∑ r ∈ F, m r = ∑ r ∈ F, μ r - T * D.length := by
      rw [← hcard, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hvalR : ((tn * cd : ℕ) : ℝ) * ((D.length * scale : ℕ) + (weighted (alpha · D) rows : ℕ)) ≤
        ((td * (d * cn) : ℕ) : ℝ) * scale + ((td * cd : ℕ) : ℝ) * (weighted beta rows : ℕ) +
          ((tn * cd : ℕ) : ℝ) * (weighted (denseCoef · D) rows : ℕ) := by
      exact_mod_cast hval
    push_cast at hvalR
    rw [hmsum] at hdual
    have e1 : T * D.length + (T * (weighted (alpha · D) rows : ℝ) -
        T * (weighted (denseCoef · D) rows : ℝ) - (weighted beta rows : ℝ)) / scale =
        ((tn * cd) * (D.length * scale + (weighted (alpha · D) rows : ℝ)) -
          (tn * cd) * (weighted (denseCoef · D) rows : ℝ) -
          (td * cd) * (weighted beta rows : ℝ)) / (td * cd * scale) := by
      rw [hT]
      field_simp
      ring
    have e2 : (d : ℝ) * (cn / cd) = (td * (d * cn)) * scale / (td * cd * scale) := by
      field_simp
    have hfinal : T * D.length + (T * (weighted (alpha · D) rows : ℝ) -
        T * (weighted (denseCoef · D) rows : ℝ) - (weighted beta rows : ℝ)) / scale ≤
        d * ((cn : ℝ) / cd) := by
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

end Branch

/-! ## Caps -/

section Caps

open Kernel
open Dense.Kernel (mem mem_iff)

variable {d : ℕ} [NeZero d]

/-- The masses of all residues are those of the labels of the list. -/
theorem sum_univ_eq {A : Finset (ZMod d)} (h0 : 0 ∈ A) {μ : ZMod d → ℝ}
    (hzero : ∀ r, r ∉ A → μ r = 0) :
    ∑ r, μ r = ∑ r ∈ (0 :: labelList A).toFinset, μ r := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun r _ hr => hzero r hr)]
  have hA : A = (0 :: labelList A).toFinset.image (Nat.cast : ℕ → ZMod d) := by
    ext y
    constructor
    · intro hy
      exact Finset.mem_image.mpr
        ⟨y.val, List.mem_toFinset.mpr ((mem_iff_val h0 y).mp hy), ZMod.natCast_zmod_val y⟩
    · intro hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact (cast_mem h0 (List.mem_toFinset.mp ha)).1
  conv_lhs => rw [hA]
  rw [Finset.sum_image]
  intro x hx y hy hxy
  have := congrArg ZMod.val hxy
  rwa [ZMod.val_cast_of_lt (cast_mem h0 (List.mem_toFinset.mp hx)).2,
    ZMod.val_cast_of_lt (cast_mem h0 (List.mem_toFinset.mp hy)).2] at this

/-- The list of a support is enumerated when every prefix may grow by its next label. -/
theorem labelList_mem_supports {A : Finset (ZMod d)} (h0 : 0 ∈ A) {b k : ℕ} {top : Bool}
    (hk : 1 ≤ k) (hcard : k * (A.card - 1) + 2 ≤ d)
    (hok : ∀ P r Q, labelList A = P ++ r :: Q → extendsOK d b k top P r = true) :
    labelList A ∈ supports d b k top d [[]] := by
  have hlen : (labelList A).length ≤ d := by
    have := labelList_length h0
    have : (labelList A).length ≤ k * (A.card - 1) := by
      rw [← this, Nat.add_sub_cancel]
      exact Nat.le_mul_of_pos_left _ hk
    omega
  have := mem_level (labelList A) (labelList_pairwise A) (fun x hx => labelList_range hx) hok
  exact level_subset_supports d b k top d 0 _ hlen _ (by simpa using this)

/-- The size bound holds for every prefix of the list of a support. -/
theorem prefix_size {A : Finset (ZMod d)} (h0 : 0 ∈ A) {k : ℕ}
    (hcard : k * (A.card - 1) + 2 ≤ d) {P Q : List ℕ} {r : ℕ} (h : labelList A = P ++ r :: Q) :
    Nat.ble (Nat.add (Nat.mul k (Nat.succ P.length)) 2) d = true := by
  have hlen := labelList_length h0
  rw [h, List.length_append, List.length_cons] at hlen
  have : k * (P.length + 1) ≤ k * (A.card - 1) := Nat.mul_le_mul_left k (by omega)
  exact Nat.ble_eq.mpr (by show k * (P.length + 1) + 2 ≤ d; omega)

/-- A reached residue of a prefix is a sum of labels. -/
theorem wordSum_of_hit {A : Finset (ZMod d)} (h0 : 0 ∈ A) {k : ℕ} {P : List ℕ}
    (hP : ∀ a ∈ P, a ∈ labelList A) {x : ℕ} (hx : hit (reach d P k) x = true) :
    WordSum A k (x : ZMod d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨hxd, w, hw, hwP, hsum⟩ := (testBit_reach hd (fun a ha => (labelList_range (hP a ha)).2)
    k x).mp hx
  refine (wordSum_iff h0).mpr ⟨w, hw, fun a ha => hP a (hwP a ha), ?_⟩
  rw [← hsum, ZMod.natCast_mod]

/-- The sums of the list of an aperiodic support pass the aperiodicity test. -/
theorem aperiodic_reach {A : Finset (ZMod d)} {k : ℕ} (hA : Support d k A) :
    aperiodic d (reach d (labelList A) k) = true := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hE : ∀ a ∈ labelList A, a < d := fun a ha => (labelList_range ha).2
  set R := reach d (labelList A) k
  rw [aperiodic, List.all_eq_true]
  intro g hg
  rw [List.mem_range'_1] at hg
  replace hg : 1 ≤ g ∧ g < d := ⟨hg.1, by have := hg.2; change g < 1 + (d - 1) at this; omega⟩
  cases hb : Nat.beq (rotate d R g) R
  · rfl
  exfalso
  have heq := Nat.eq_of_beq_eq_true hb
  have hper := hA.aperiodic (g : ZMod d) fun y hy => by
    obtain ⟨w, hw, hwE, hsum⟩ := (wordSum_iff hA.zero_mem).mp hy
    have hyR : R.testBit y.val = true := (testBit_reach hd hE k y.val).mpr
      ⟨ZMod.val_lt y, w, hw, hwE, by rw [← hsum, ZMod.val_natCast]⟩
    have hxd : (y.val + g) % d < d := Nat.mod_lt _ hd
    have hback : ((y.val + g) % d + d - g) % d = y.val := by
      refine mod_eq_of_cast (ZMod.val_lt y) ?_
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_self,
        ZMod.natCast_zmod_val]
      ring
    have hxR : R.testBit ((y.val + g) % d) = true := by
      rw [← heq, testBit_rotate (low_reach hd _ k) hg.2, hback, hyR]
      simp [hxd]
    have := wordSum_of_hit hA.zero_mem (fun a ha => ha) hxR
    rwa [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val, add_comm] at this
  have : d ∣ g := (ZMod.natCast_eq_zero_iff g d).mp hper
  exact absurd (Nat.le_of_dvd hg.1 this) (by omega)

/-- **Top cap from the kernel check.** -/
theorem topCap_of_check {b k tn td cn cd : ℕ} {certs : List (List Branch)} (hk : 1 ≤ k)
    (htd : 0 < td) (hcd : 0 < cd) (h : check d b k true tn td cn cd certs = true) :
    TopCap d b k (2 * ((tn : ℝ) / td)) ((cn : ℝ) / cd) := by
  intro A hA hmiss μ hrows
  have h0 := hA.zero_mem
  have hsupp := labelList_mem_supports h0 hk hA.card (top := true) (b := b) fun P r Q hPQ => by
    rw [extendsOK, prefix_size h0 hA.card hPQ, Bool.true_and, Bool.not_true, Bool.false_or,
      Bool.not_eq_true']
    cases hx : hit (reach d (P ++ [r]) k) b
    · rfl
    exfalso
    refine hmiss (wordSum_of_hit h0 (fun a ha => ?_) hx)
    rw [hPQ]
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (by simp_all)
  have hprob : (labelList A, none) ∈ problems d b k true := by
    rw [problems, List.mem_flatMap]
    refine ⟨_, hsupp, ?_⟩
    dsimp only
    rw [aperiodic_reach hA]
    simp [shifts]
  obtain ⟨brs, hbrs⟩ := branchesOK_of_checkAll h _ hprob
  obtain ⟨br, hbr⟩ := branchOK_of_branchesOK hbrs _ (filter_mem_subsets
    (fun r : ℕ => decide ((tn : ℝ) / td < μ r)) _)
  rw [sum_univ_eq h0 hrows.zero_of_notMem]
  exact branch_sound h0 htd hcd hrows (fun s hs => absurd hs (by simp)) hbr

/-- **Shifted cap from the kernel check.** -/
theorem shiftedCap_of_check {b k tn td cn cd : ℕ} {certs : List (List Branch)} (hk : 1 ≤ k)
    (htd : 0 < td) (hcd : 0 < cd) (h : check d b k false tn td cn cd certs = true) :
    ShiftedCap d b k (2 * ((tn : ℝ) / td)) ((cn : ℝ) / cd) := by
  intro A hA r hr hmiss μ hrows hshift
  have h0 := hA.zero_mem
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hsupp := labelList_mem_supports h0 hk hA.card (top := false) (b := b) fun P r Q hPQ => by
    rw [extendsOK, prefix_size h0 hA.card hPQ]
    rfl
  have hrv := (mem_iff_val h0 r).mp hr
  have hcast : (((2 * r.val) % d : ℕ) : ZMod d) = r + r := by
    rw [ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hprob : (labelList A, some ((2 * r.val) % d)) ∈ problems d b k false := by
    rw [problems, List.mem_flatMap]
    refine ⟨_, hsupp, ?_⟩
    dsimp only
    rw [aperiodic_reach hA, Bool.cond_true, List.mem_map]
    refine ⟨some ((2 * r.val) % d), ?_, rfl⟩
    simp only [shifts, Bool.false_eq_true, ↓reduceIte]
    rw [List.mem_filterMap]
    refine ⟨r.val, hrv, ?_⟩
    cases hx : hit (reach d (labelList A) k) (Nat.mod (Nat.sub (Nat.add b (Nat.mul 2 d))
      (Nat.mul 2 r.val)) d)
    · rfl
    exfalso
    apply hmiss
    have := wordSum_of_hit h0 (fun a ha => ha) hx
    have hv := ZMod.val_lt r
    convert this using 1
    show _ = (((b + 2 * d - 2 * r.val) % d : ℕ) : ZMod d)
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  obtain ⟨brs, hbrs⟩ := branchesOK_of_checkAll h _ hprob
  obtain ⟨br, hbr⟩ := branchOK_of_branchesOK hbrs _ (filter_mem_subsets
    (fun r : ℕ => decide ((tn : ℝ) / td < μ r)) _)
  rw [sum_univ_eq h0 hrows.zero_of_notMem]
  refine branch_sound h0 htd hcd hrows (fun s hs => ?_) hbr
  obtain rfl := Option.some.inj hs
  rw [hcast]
  convert hshift using 2

end Caps

end Erdos361.Certificates.LowBandsDense
