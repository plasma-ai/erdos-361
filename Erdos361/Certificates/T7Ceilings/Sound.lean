module

public import Erdos361.Certificates.T7CapOrders.Sound
public import Erdos361.Certificates.T7Ceilings.Checker
public import Erdos361.Certificates.T7Ceilings.Rows
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Soundness of the checker of the zero-label ceilings at 23/60

`bound_of_index`: if the branches of an index pass `indexOK`, then nonnegative masses `μ` that
satisfy the rows `CeilingRows` have total at most `e/12`.

The support of `μ` is the set of nonzero labels of positive mass. It misses the target, so its
labels are a sublist of the allowed labels, and `indexOK` gives its branch. A rejecting word
over the support has positive mass but a tail row with right side at most zero, so a rejected
support does not occur. A dual certificate is applied by `sum_le_of_dual_finset`, as in
`T7CapOrders.bound_of_blocks`, with one variable for each label of `0 :: Π`.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Ceilings

open T7CapOrders (labels lt_of_mem_labels natCast_mem_of_mem_labels labels_pairwise
  toFinset_labels sublist_of_subset sum_map_eq_sum_count word sum_word sum_word_eq)

namespace Kernel

/-- The load of a label, divided by the common denominator, is the weighted sum of the
coefficients. -/
theorem load_div (rows : List Row) (scale t : ℕ) :
    (rows.map fun r => ((r.weight : ℝ) / scale) * (coeff r t : ℝ)).sum =
      (load t rows : ℝ) / scale := by
  induction rows with
  | nil => simp [load]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, load, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

/-- The cost, divided by `120` and the common denominator, is the weighted sum of the right
sides. -/
theorem cost_div (c : ℕ) (rows : List Row) (scale : ℕ) (packing : ℕ := 41) :
    (rows.map fun r =>
      ((r.weight : ℝ) / scale) * ((rhs c r.family r.word.length packing : ℝ) / 120)).sum =
      (cost c rows packing : ℝ) / (120 * scale) := by
  induction rows with
  | nil => simp [cost]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, cost, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

end Kernel

/-- The right side of a tail row is at least `k s - 1 + c`. -/
theorem le_rhs_tail (c k : ℕ) (packing : ℕ := 41) :
    (k : ℝ) * (23 / 60) - 1 + c / 120 ≤ (Kernel.rhs c .tail k packing : ℝ) / 120 := by
  have h : 46 * k + c ≤ Kernel.rhs c .tail k packing + 120 := by
    unfold Kernel.rhs
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    omega
  have h' : 46 * (k : ℝ) + c ≤ Kernel.rhs c .tail k packing + 120 := by exact_mod_cast h
  linarith

/-- The right side of a zero-class row. -/
theorem rhs_zero (c : ℕ) {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ 8) (packing : ℕ := 41) :
    (Kernel.rhs c .zero k packing : ℝ) / 120 = 23 / 60 + max 0 ((k : ℝ) * (23 / 60) - 1) := by
  have h : Kernel.rhs c .zero k packing = if k ≤ 2 then 46 else 46 * k - 74 := by
    unfold Kernel.rhs
    simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq]
  interval_cases k <;> norm_num [h, max_def]

variable {e : ℕ} [NeZero e]

omit [NeZero e] in
/-- A valid word has length `2` to `8`, lies in the labels `Q` and sums to the target. -/
theorem of_wordOK {bn : ℕ} {Q w : List ℕ} (h : Kernel.wordOK e bn Q w = true) :
    2 ≤ w.length ∧ w.length ≤ 8 ∧ (∀ x ∈ w, x ∈ Q) ∧ ∑ i, word (e := e) w i = bn := by
  simp only [Kernel.wordOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
    T7CapOrders.Kernel.mem_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, hw⟩, hb⟩ := h
  refine ⟨h1, h2, hw, ?_⟩
  rw [sum_word_eq, ← ZMod.natCast_mod]
  exact congrArg _ (Nat.eq_of_beq_eq_true hb)

/-- The support of the masses `μ`: the nonzero labels of positive mass. -/
noncomputable def positiveLabels (μ : ZMod e → ℝ) : Finset (ZMod e) := by
  classical
  exact Finset.univ.filter fun r => r ≠ 0 ∧ 0 < μ r

/-- The members of the support are the nonzero labels of positive mass. -/
theorem mem_positiveLabels {μ : ZMod e → ℝ} {r : ZMod e} :
    r ∈ positiveLabels μ ↔ r ≠ 0 ∧ 0 < μ r := by
  unfold positiveLabels
  simp

/-- The total mass is the mass of label `0` and of the support. -/
theorem sum_eq_positiveLabels {μ : ZMod e → ℝ} (hμ : ∀ r, 0 ≤ μ r) :
    ∑ r, μ r = μ 0 + ∑ r ∈ positiveLabels μ, μ r := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  congr 1
  refine (Finset.sum_subset (fun r hr => Finset.mem_erase.mpr
    ⟨(mem_positiveLabels.mp hr).1, Finset.mem_univ _⟩) fun r hr hrQ => ?_).symm
  have hr0 := (Finset.mem_erase.mp hr).1
  have : ¬ 0 < μ r := fun h => hrQ (mem_positiveLabels.mpr ⟨hr0, h⟩)
  linarith [hμ r]

/-- The labels of the support form a sublist of the allowed labels. -/
theorem labels_mem_allowed {bn : ℕ} {μ : ZMod e → ℝ} (hb : μ (bn : ZMod e) = 0) :
    labels (positiveLabels μ) ∈ (Kernel.allowed e bn).sublists := by
  rw [List.mem_sublists]
  refine sublist_of_subset (labels_pairwise _) (List.pairwise_lt_range.filter _) fun x hx => ?_
  have hxQ := mem_positiveLabels.mp (natCast_mem_of_mem_labels hx)
  rw [Kernel.allowed, List.mem_filter, List.mem_range]
  refine ⟨lt_of_mem_labels hx, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  refine ⟨fun h => hxQ.1 (by rw [h, Nat.cast_zero]), fun h => ?_⟩
  rw [h, hb] at hxQ
  exact lt_irrefl 0 hxQ.2

/-- A word over the labels of the support has nonzero labels of positive mass. -/
theorem word_positive {μ : ZMod e → ℝ} {w : List ℕ}
    (hw : ∀ x ∈ w, x ∈ labels (positiveLabels μ)) (i : Fin w.length) :
    word (e := e) w i ≠ 0 ∧ 0 < μ (word w i) :=
  mem_positiveLabels.mp (natCast_mem_of_mem_labels (hw _ (List.getElem_mem _)))

/-- Every row that passes `rowOK` holds for masses that satisfy `CeilingRows`. -/
theorem row_sound {bn cn packing : ℕ} {μ : ZMod e → ℝ}
    (hrows : CeilingRows e bn (cn / 120) μ (packing / 120)) {r : Row}
    (hr : Kernel.rowOK e bn (labels (positiveLabels μ)) r = true) :
    ∑ t ∈ (0 :: labels (positiveLabels μ)).toFinset, (Kernel.coeff r t : ℝ) * μ t ≤
      (Kernel.rhs cn r.family r.word.length packing : ℝ) / 120 := by
  obtain ⟨family, w, weight⟩ := r
  set Q := labels (positiveLabels μ) with hQ
  -- A word over the labels of the support has its masses as a sum over `0 :: Π`.
  have hsum : (∀ x ∈ w, x ∈ Q) →
      ∑ t ∈ (0 :: Q).toFinset, (w.count t : ℝ) * μ t = ∑ i, μ (word w i) := fun h => by
    rw [sum_word, sum_map_eq_sum_count (L := (0 :: Q).toFinset) fun x hx => by simp [h x hx]]
  cases family with
  | pack =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true,
      T7CapOrders.Kernel.mem_iff] at hr
    obtain ⟨hlen, hmem⟩ := hr
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu := hmem u (List.mem_singleton_self u)
    have hP := hrows.pack (u : ZMod e)
    simp only [Kernel.coeff, T7CapOrders.Kernel.count_eq]
    rw [← sum_map_eq_sum_count (L := (0 :: Q).toFinset) fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact List.mem_toFinset.mpr hu]
    simpa only [List.map_singleton, List.sum_singleton, Kernel.rhs] using hP
  | tail =>
    simp only [Kernel.rowOK] at hr
    obtain ⟨h1, -, hw, hb⟩ := of_wordOK hr
    simp only [Kernel.coeff, T7CapOrders.Kernel.count_eq]
    rw [hsum hw]
    exact (hrows.tail _ _ (by omega) (word_positive hw) hb).trans (le_rhs_tail cn _ packing)
  | zero =>
    simp only [Kernel.rowOK] at hr
    obtain ⟨h1, h2, hw, hb⟩ := of_wordOK hr
    simp only [Kernel.coeff, T7CapOrders.Kernel.count_eq, cond_beq, Nat.add_eq, Nat.cast_add,
      add_mul, Finset.sum_add_distrib]
    rw [hsum hw, rhs_zero cn h1 h2 packing]
    have h0 : ∑ t ∈ (0 :: Q).toFinset, (((if t = 0 then 1 else 0 : ℕ) : ℝ) * μ t) = μ 0 := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht => by simp [ht]]
      simp
    rw [h0]
    linarith [hrows.zero _ _ (by omega) (word_positive hw) hb]

/-- A branch that passes `branchOK` for the support of `μ` bounds its total by `e/12`. -/
theorem branchOK_sound {bn cn packing : ℕ} {μ : ZMod e → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    (hrows : CeilingRows e bn (cn / 120) μ (packing / 120)) {br : Branch}
    (hbr : branchOK e bn cn br packing = true)
    (hlabels : br.labels = labels (positiveLabels μ)) :
    μ 0 + ∑ r ∈ positiveLabels μ, μ r ≤ e / 12 := by
  classical
  cases br with
  | reject Q w =>
    -- The rejecting word has positive mass but a tail row with right side at most zero.
    simp only [branchOK, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at hbr
    obtain ⟨hw, hk⟩ := hbr
    rw [Branch.labels] at hlabels
    subst hlabels
    obtain ⟨h1, -, hwQ, hb⟩ := of_wordOK hw
    have hpos := word_positive hwQ
    have htail := hrows.tail _ _ (by omega) hpos hb
    have hk' : 46 * (w.length : ℝ) + cn ≤ 120 := by exact_mod_cast hk
    have hmass : 0 < ∑ i, μ (word w i) :=
      Finset.sum_pos (fun i _ => (hpos i).2) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exfalso
    linarith
  | dual Q scale rows =>
    simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hbr
    obtain ⟨⟨⟨hscale, hrowsOK⟩, hloads⟩, hcost⟩ := hbr
    rw [Branch.labels] at hlabels
    subst hlabels
    -- The objective is the total mass of the variables `0 :: Π`.
    have hobj : μ 0 + ∑ r ∈ positiveLabels μ, μ r =
        ∑ t ∈ (0 :: labels (positiveLabels μ)).toFinset, μ (t : ZMod e) := by
      have h0 : (0 : ℕ) ∉ (labels (positiveLabels μ)).toFinset := fun h =>
        (mem_positiveLabels.mp (natCast_mem_of_mem_labels (List.mem_toFinset.mp h))).1
          Nat.cast_zero
      rw [List.toFinset_cons, Finset.sum_insert h0, toFinset_labels,
        Finset.sum_image fun x _ y _ h => ZMod.val_injective e h, Nat.cast_zero]
      simp only [ZMod.natCast_zmod_val]
    have hscale' : (0 : ℝ) < scale := by exact_mod_cast hscale
    have hdual : ∑ t ∈ (0 :: labels (positiveLabels μ)).toFinset, μ (t : ZMod e) ≤
        (rows.map fun r =>
          ((r.weight : ℝ) / scale) * ((Kernel.rhs cn r.family r.word.length packing : ℝ) / 120)).sum :=
      sum_le_of_dual_finset rows _ (fun r => (r.weight : ℝ) / scale)
        (fun r t => (Kernel.coeff r t : ℝ))
        (fun r => (Kernel.rhs cn r.family r.word.length packing : ℝ) / 120)
        (fun t => μ (t : ZMod e)) (fun t _ => hμ _) (fun r _ => by positivity)
        (fun r hr => row_sound hrows (hrowsOK r hr)) fun t ht => by
          rw [Kernel.load_div, le_div_iff₀ hscale', one_mul]
          exact_mod_cast hloads t (List.mem_toFinset.mp ht)
    rw [Kernel.cost_div cn rows scale packing] at hdual
    have hcost' : (Kernel.cost cn rows packing : ℝ) ≤ 10 * (e * scale) := by exact_mod_cast hcost
    rw [hobj]
    rw [le_div_iff₀ (by positivity)] at hdual
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

/-- Branches that pass `indexOK` bound the total of nonnegative masses that satisfy
`CeilingRows` by `e/12`. -/
theorem bound_of_index {bn cn packing : ℕ} {branches : List Branch}
    (hok : indexOK e bn cn branches packing = true) {μ : ZMod e → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    (hrows : CeilingRows e bn (cn / 120) μ (packing / 120)) : ∑ r, μ r ≤ e / 12 := by
  simp only [indexOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hlist, hbranches⟩ := hok
  have hmem : labels (positiveLabels μ) ∈ branches.map Branch.labels :=
    hlist ▸ labels_mem_allowed hrows.empty
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  rw [sum_eq_positiveLabels hμ]
  exact branchOK_sound hμ hrows (hbranches br hbr) hlabels

end Erdos361.Certificates.T7Ceilings
