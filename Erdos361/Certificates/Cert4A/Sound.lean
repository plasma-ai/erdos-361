module

public import Erdos361.Certificates.Cert4A.Checker
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Soundness of the checker of Certificate 4.A

`bound_of_blocks`: if the blocks of an index `e` list the cores of `Kernel.cores` and pass
`blockOK`, then every branch `(C, Π)` of that index has objective at most `37/364`: nonnegative
masses `μ` that satisfy the rows (P), (ii), (iii) and (iv) of the branch for words of length at
most `8` have `(μ 0 + ∑_{r ∈ Π} μ r)/e ≤ 37/364`.

A set of residues enters the checker as the increasing list of their values (`labels`). The
proof has two parts. The first finds the certificate of a branch: the labels of `C` form a
sublist of `List.range e` that passes `validCore`, so they are a core, and the labels of `Π` form
a sublist of the allowed labels. The second applies the certificate by `sum_le_of_dual_finset`,
with one variable for each label of `0 :: Π`: each certified row is an instance of a hypothesis,
and its right side, in units of `1/312`, is the right side of that hypothesis.
-/

@[expose] public section

namespace Erdos361.Certificates.Cert4A

namespace Kernel

/-- `mem` decides membership. -/
theorem mem_iff (x : ℕ) (l : List ℕ) : mem x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons y l ih =>
    rw [mem, Bool.or_eq_true, ih, List.mem_cons]
    cases h : Nat.beq x y
    · simp [Nat.ne_of_beq_eq_false h]
    · simp [Nat.eq_of_beq_eq_true h]

/-- `count` counts copies. -/
theorem count_eq (x : ℕ) (l : List ℕ) : count x l = l.count x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [count, cond_beq, List.count_cons, ih]
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]

/-- `sum` is `List.sum`. -/
theorem sum_eq (l : List ℕ) : sum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [sum, List.sum_cons, ih, Nat.add_eq]

/-- `reflect e b x` is the label of `b - x`. -/
theorem natCast_reflect (e b x : ℕ) [NeZero e] :
    ((reflect e b x : ℕ) : ZMod e) = b - x := by
  have he : ((e - 1 : ℕ) : ZMod e) = -1 := by
    rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [show reflect e b x = (b + (e - 1) * x) % e from rfl, ZMod.natCast_mod]
  push_cast [he]
  ring

/-- The load of a label, divided by the common denominator, is the weighted sum of the
coefficients. -/
theorem load_div (rows : List Row) (scale t : ℕ) :
    (rows.map fun r => ((r.weight : ℚ) / scale) * (coeff r t : ℚ)).sum =
      (load t rows : ℚ) / scale := by
  induction rows with
  | nil => simp [load]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, load, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

/-- The cost, divided by `312` and the common denominator, is the weighted sum of the right
sides. -/
theorem cost_div (rows : List Row) (scale : ℕ) :
    (rows.map fun r => ((r.weight : ℚ) / scale) * ((rhs r.family r.word.length : ℚ) / 312)).sum =
      (cost rows : ℚ) / (312 * scale) := by
  induction rows with
  | nil => simp [cost]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, cost, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

end Kernel

variable {e : ℕ} [NeZero e]

/-- The values of a set of residues, as an increasing list. -/
def labels (S : Finset (ZMod e)) : List ℕ := (S.image ZMod.val).sort (· ≤ ·)

omit [NeZero e] in
/-- The members of `labels S` are the values of the members of `S`. -/
theorem mem_labels {S : Finset (ZMod e)} {x : ℕ} : x ∈ labels S ↔ ∃ r ∈ S, r.val = x := by
  rw [labels, Finset.mem_sort, Finset.mem_image]

/-- The members of `labels S` are below `e`. -/
theorem lt_of_mem_labels {S : Finset (ZMod e)} {x : ℕ} (hx : x ∈ labels S) : x < e := by
  obtain ⟨r, -, rfl⟩ := mem_labels.mp hx
  exact ZMod.val_lt r

/-- A label of `S` is the value of a member of `S`. -/
theorem natCast_mem_of_mem_labels {S : Finset (ZMod e)} {x : ℕ} (hx : x ∈ labels S) :
    (x : ZMod e) ∈ S := by
  obtain ⟨r, hr, rfl⟩ := mem_labels.mp hx
  rwa [ZMod.natCast_zmod_val]

omit [NeZero e] in
/-- A value below `e` whose residue lies in `S` is a label of `S`. -/
theorem mem_labels_of_natCast_mem {S : Finset (ZMod e)} {x : ℕ} (hx : x < e)
    (h : (x : ZMod e) ∈ S) : x ∈ labels S :=
  mem_labels.mpr ⟨x, h, ZMod.val_cast_of_lt hx⟩

omit [NeZero e] in
/-- The labels of a set are increasing. -/
theorem labels_pairwise (S : Finset (ZMod e)) : (labels S).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

/-- The number of labels of a set is its size. -/
theorem length_labels (S : Finset (ZMod e)) : (labels S).length = S.card := by
  rw [labels, Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective e)]

omit [NeZero e] in
/-- The labels of a set, as a finite set, are the values of its members. -/
theorem toFinset_labels (S : Finset (ZMod e)) : (labels S).toFinset = S.image ZMod.val :=
  Finset.sort_toFinset _ _

/-- An increasing list whose members lie in an increasing list is a sublist of it. -/
theorem sublist_of_subset {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (h : l₁ ⊆ l₂) : l₁.Sublist l₂ :=
  List.sublist_of_subperm_of_pairwise (List.subperm_of_subset h₁.nodup h) h₁ h₂

/-- The labels of a valid set `C` form a core. -/
theorem labels_mem_cores {bn : ℕ} {C : Finset (ZMod e)} (h0 : (0 : ZMod e) ∈ C)
    (hcard : 2 * C.card + 1 = e) (hC : Disjoint C (C.image fun c => (bn : ZMod e) - c)) :
    labels C ∈ Kernel.cores e bn := by
  rw [Kernel.cores, List.mem_filter, List.mem_sublists]
  refine ⟨sublist_of_subset (labels_pairwise C) List.pairwise_lt_range fun x hx =>
    List.mem_range.mpr (lt_of_mem_labels hx), ?_⟩
  simp only [Kernel.validCore, Bool.and_eq_true, Kernel.mem_iff, Nat.beq_eq, List.all_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true]
  refine ⟨⟨mem_labels_of_natCast_mem (Nat.pos_of_neZero e) (by simpa using h0), ?_⟩, ?_⟩
  · rw [Nat.mul_eq, Nat.add_eq, length_labels, hcard]
  · intro x hx hr
    have hc := natCast_mem_of_mem_labels hx
    have hr' := natCast_mem_of_mem_labels hr
    rw [Kernel.natCast_reflect] at hr'
    exact Finset.disjoint_left.mp hC hr' (Finset.mem_image_of_mem _ hc)

/-- The labels of a valid set `Π` form a sublist of the allowed labels. -/
theorem labels_mem_allowed {bn : ℕ} {C Q : Finset (ZMod e)}
    (hQ : Disjoint Q (C.image fun c => (bn : ZMod e) - c)) (h0Q : (0 : ZMod e) ∉ Q) :
    labels Q ∈ (Kernel.allowed e bn (labels C)).sublists := by
  rw [List.mem_sublists]
  refine sublist_of_subset (labels_pairwise Q) (List.pairwise_lt_range.filter _) fun x hx => ?_
  have hxQ := natCast_mem_of_mem_labels hx
  rw [Kernel.allowed, List.mem_filter, List.mem_range]
  refine ⟨lt_of_mem_labels hx, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Kernel.mem_iff, Nat.beq_eq]
  refine ⟨fun h => h0Q (by rwa [h, Nat.cast_zero] at hxQ), fun hr => ?_⟩
  have hc := natCast_mem_of_mem_labels hr
  rw [Kernel.natCast_reflect] at hc
  exact Finset.disjoint_left.mp hQ hxQ (Finset.mem_image.mpr ⟨_, hc, sub_sub_cancel _ _⟩)

/-- A sum over the members of a list of labels is a sum over any set that contains them,
weighted by multiplicity. -/
theorem sum_map_eq_sum_count {w : List ℕ} {L : Finset ℕ} (hw : ∀ x ∈ w, x ∈ L) (f : ℕ → ℚ) :
    (w.map f).sum = ∑ x ∈ L, (w.count x : ℚ) * f x := by
  classical
  rw [Finset.sum_list_map_count w f]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (fun x hx => hw x (List.mem_toFinset.mp hx)) fun x _ hx => ?_
  rw [List.count_eq_zero_of_not_mem (by simpa using hx), Nat.cast_zero, zero_mul]

/-- The right side of a tail row. -/
theorem rhs_tail {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ 8) :
    (Kernel.rhs .tail k : ℚ) / 312 = k * (11 / 26) - 1 + 11 / 24 := by
  have h : Kernel.rhs .tail k + 169 = 132 * k := by
    unfold Kernel.rhs
    simp only [Nat.mul_eq, Nat.sub_eq]
    omega
  have h' : (Kernel.rhs .tail k : ℚ) + 169 = 132 * k := by exact_mod_cast h
  linarith

/-- The right side of a zero-class row. -/
theorem rhs_zero {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 8) :
    (Kernel.rhs .zero k : ℚ) / 312 =
      11 / 26 + max 0 ((k : ℚ) * (11 / 26) - 1) + max 0 (11 / 24 - 11 / 26) := by
  have h : Kernel.rhs .zero k = if k ≤ 2 then 143 else 132 * k - 169 := by
    unfold Kernel.rhs
    simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq]
  interval_cases k <;> norm_num [h, max_def]

/-- The right side of a receiver row. -/
theorem rhs_receiver {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ 8) :
    (Kernel.rhs .receiver k : ℚ) / 312 = k * (11 / 26) - 1 + max 0 (11 / 24 - 11 / 26) +
      max 0 (1 - ((k : ℚ) - 1) * (11 / 26) - 1 / 24) := by
  have h : Kernel.rhs .receiver k = if k ≤ 3 then 130 else 132 * k - 301 := by
    unfold Kernel.rhs
    simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq]
  interval_cases k <;> norm_num [h, max_def]

/-- A word of labels, as a function on its positions with values in `ZMod e`. -/
def word (w : List ℕ) : Fin w.length → ZMod e := fun i => (w[i.1] : ZMod e)

omit [NeZero e] in
/-- The masses of a word of labels. -/
theorem sum_word (μ : ZMod e → ℚ) (w : List ℕ) :
    ∑ i, μ (word w i) = (w.map fun x : ℕ => μ x).sum :=
  Fin.sum_univ_fun_getElem w fun x => μ x

omit [NeZero e] in
/-- The sum of a word of labels. -/
theorem sum_word_eq (w : List ℕ) : ∑ i, word (e := e) w i = (Kernel.sum w : ZMod e) := by
  rw [Kernel.sum_eq, Nat.cast_list_sum]
  exact Fin.sum_univ_fun_getElem w fun x => (x : ZMod e)

/-- Every row that passes `rowOK` holds for masses that satisfy the hypotheses of its family. -/
theorem row_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {μ : ZMod e → ℚ} (hP : ∀ r ∈ insert 0 Q, μ r ≤ 11 / 26 - 1 / 24)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * (11 / 26) - 1 + 11 / 24)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b →
      μ 0 + ∑ i, μ (w i) ≤ 11 / 26 + max 0 ((k : ℚ) * (11 / 26) - 1) + max 0 (11 / 24 - 11 / 26))
    (hiv : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → (∃ i, w i ∈ C) →
      ∑ i, μ (w i) ≤ k * (11 / 26) - 1 + max 0 (11 / 24 - 11 / 26) +
        max 0 (1 - ((k : ℚ) - 1) * (11 / 26) - 1 / 24))
    {r : Row} (hr : Kernel.rowOK e bn (labels C) (labels Q) r = true) :
    ∑ t ∈ (0 :: labels Q).toFinset, (Kernel.coeff r t : ℚ) * μ t ≤
      (Kernel.rhs r.family r.word.length : ℚ) / 312 := by
  obtain ⟨family, w, weight⟩ := r
  -- A word over the labels of `Π` lies in `Π`, and its masses are a sum over `0 :: Π`.
  have hwQ : (∀ x ∈ w, x ∈ labels Q) → ∀ i, word w i ∈ Q := fun h i =>
    natCast_mem_of_mem_labels (h _ (List.getElem_mem _))
  have hsum : (∀ x ∈ w, x ∈ labels Q) →
      ∑ t ∈ (0 :: labels Q).toFinset, (w.count t : ℚ) * μ t = ∑ i, μ (word w i) := fun h => by
    rw [sum_word, sum_map_eq_sum_count (L := (0 :: labels Q).toFinset) fun x hx => by
      simp [h x hx]]
  have htarget : Nat.beq (Nat.mod (Kernel.sum w) e) bn = true → ∑ i, word w i = b := fun h => by
    rw [sum_word_eq, ← ZMod.natCast_mod, ← hb]
    exact congrArg _ (Nat.eq_of_beq_eq_true h)
  cases family with
  | pack =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Kernel.mem_iff] at hr
    obtain ⟨hlen, hmem⟩ := hr
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu := hmem u (List.mem_singleton_self u)
    have hP' : μ u ≤ 11 / 26 - 1 / 24 := by
      refine hP _ ?_
      rcases List.mem_cons.mp hu with rfl | hu
      · simp
      · exact Finset.mem_insert_of_mem (natCast_mem_of_mem_labels hu)
    simp only [Kernel.coeff, Kernel.count_eq]
    rw [← sum_map_eq_sum_count (L := (0 :: labels Q).toFinset) fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact List.mem_toFinset.mpr hu]
    show _ ≤ ((119 : ℕ) : ℚ) / 312
    norm_num at hP' ⊢
    linarith
  | tail =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, hw⟩, hc⟩ := hr
    have hc' := natCast_mem_of_mem_labels hc
    rw [Kernel.natCast_reflect, hb, ← sum_word_eq] at hc'
    simp only [Kernel.coeff, Kernel.count_eq]
    rw [hsum hw, rhs_tail h1 h2]
    exact hii _ _ (by omega) h2 (hwQ hw) hc'
  | zero =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, hw⟩, hb'⟩ := hr
    simp only [Kernel.coeff, Kernel.count_eq, cond_beq, Nat.add_eq, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [hsum hw, rhs_zero h1 h2]
    have h0 : ∑ t ∈ (0 :: labels Q).toFinset, (((if t = 0 then 1 else 0 : ℕ) : ℚ) * μ t) =
        μ 0 := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht => by simp [ht]]
      simp
    rw [h0]
    linarith [hiii _ _ h1 h2 (hwQ hw) (htarget hb')]
  | receiver =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.any_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨⟨h1, h2⟩, hw⟩, hb'⟩, x, hx, hxC⟩ := hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [Kernel.coeff, Kernel.count_eq]
    rw [hsum hw, rhs_receiver h1 h2]
    exact hiv _ _ h1 h2 (hwQ hw) (htarget hb') ⟨⟨i, by omega⟩, natCast_mem_of_mem_labels hxC⟩

/-- A branch certificate that passes `branchOK` bounds the objective of its branch by
`37/364`. -/
theorem branchOK_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {br : Branch} (hbr : branchOK e bn (labels C) br = true) (hlabels : br.labels = labels Q)
    (h0Q : (0 : ZMod e) ∉ Q) {μ : ZMod e → ℚ} (hμ : ∀ r, 0 ≤ μ r)
    (hP : ∀ r ∈ insert 0 Q, μ r ≤ 11 / 26 - 1 / 24)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * (11 / 26) - 1 + 11 / 24)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b →
      μ 0 + ∑ i, μ (w i) ≤ 11 / 26 + max 0 ((k : ℚ) * (11 / 26) - 1) + max 0 (11 / 24 - 11 / 26))
    (hiv : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → (∃ i, w i ∈ C) →
      ∑ i, μ (w i) ≤ k * (11 / 26) - 1 + max 0 (11 / 24 - 11 / 26) +
        max 0 (1 - ((k : ℚ) - 1) * (11 / 26) - 1 / 24)) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ 37 / 364 := by
  classical
  simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hbr
  obtain ⟨⟨⟨hscale, hrows⟩, hloads⟩, hcost⟩ := hbr
  rw [hlabels] at hrows hloads
  -- The objective is the total mass of the variables `0 :: Π`.
  have hobj : μ 0 + ∑ r ∈ Q, μ r = ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod e) := by
    have h0 : (0 : ℕ) ∉ (labels Q).toFinset := fun h =>
      h0Q (by simpa using natCast_mem_of_mem_labels (List.mem_toFinset.mp h))
    rw [List.toFinset_cons, Finset.sum_insert h0, toFinset_labels,
      Finset.sum_image fun x _ y _ h => ZMod.val_injective e h, Nat.cast_zero]
    simp only [ZMod.natCast_zmod_val]
  have hscale' : (0 : ℚ) < br.scale := by exact_mod_cast hscale
  have hdual : ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod e) ≤ (br.rows.map fun r =>
      ((r.weight : ℚ) / br.scale) * ((Kernel.rhs r.family r.word.length : ℚ) / 312)).sum :=
    sum_le_of_dual_finset br.rows (0 :: labels Q).toFinset (fun r => (r.weight : ℚ) / br.scale)
      (fun r t => (Kernel.coeff r t : ℚ)) (fun r => (Kernel.rhs r.family r.word.length : ℚ) / 312)
      (fun t => μ (t : ZMod e)) (fun t _ => hμ _) (fun r _ => by positivity)
      (fun r hr => row_sound hb hP hii hiii hiv (hrows r hr)) fun t ht => by
        rw [Kernel.load_div, le_div_iff₀ hscale', one_mul]
        exact_mod_cast hloads t (List.mem_toFinset.mp ht)
  rw [Kernel.cost_div] at hdual
  have hcost' : (7 : ℚ) * Kernel.cost br.rows ≤ 222 * (e * br.scale) := by
    exact_mod_cast hcost
  have he : (0 : ℚ) < e := by exact_mod_cast Nat.pos_of_neZero e
  rw [hobj, div_le_iff₀ he]
  rw [le_div_iff₀ (by positivity)] at hdual
  nlinarith

/-- Blocks that list the cores of `Kernel.cores` and pass `blockOK` bound the objective of every
branch of the index by `37/364`. -/
theorem bound_of_blocks {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {blocks : List Block}
    (hcores : blocks.map Block.core = Kernel.cores e bn)
    (hok : blocks.all (blockOK e bn) = true) {C Q : Finset (ZMod e)} {μ : ZMod e → ℚ}
    (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => b - c)) (hQ : Disjoint Q (C.image fun c => b - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r)
    (hP : ∀ r ∈ insert 0 Q, μ r ≤ 11 / 26 - 1 / 24)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * (11 / 26) - 1 + 11 / 24)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b →
      μ 0 + ∑ i, μ (w i) ≤ 11 / 26 + max 0 ((k : ℚ) * (11 / 26) - 1) + max 0 (11 / 24 - 11 / 26))
    (hiv : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → (∃ i, w i ∈ C) →
      ∑ i, μ (w i) ≤ k * (11 / 26) - 1 + max 0 (11 / 24 - 11 / 26) +
        max 0 (1 - ((k : ℚ) - 1) * (11 / 26) - 1 / 24)) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ 37 / 364 := by
  subst hb
  have hcore : labels C ∈ blocks.map Block.core := hcores ▸ labels_mem_cores h0 hcard hC
  obtain ⟨blk, hblk, hcore⟩ := List.mem_map.mp hcore
  have hblk' := List.all_eq_true.mp hok blk hblk
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk'
  obtain ⟨hlist, hbranches⟩ := hblk'
  rw [hcore] at hlist hbranches
  have hmem : labels Q ∈ blk.branches.map Branch.labels := hlist ▸ labels_mem_allowed hQ h0Q
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  exact branchOK_sound rfl (hbranches br hbr) hlabels h0Q hμ hP hii hiii hiv

end Erdos361.Certificates.Cert4A
