module

public import Erdos361.Certificates.T3Pairs.Checker
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness of the checker of the T3 pairs certificate

`bound_of_blocks`: if the blocks of an index `e` list the cores of `Kernel.cores` and pass
`blockOK`, then every branch `(C, Π)` of that index has objective at most `(3s - 1/2)/7` at every
cutoff `s ∈ [2/5, 11/24]`: nonnegative masses `μ` that satisfy the rows (P), (ii) and (iii) of the
branch for words of length at most `7` have `(μ 0 + ∑_{r ∈ Π} μ r)/e ≤ (3s - 1/2)/7`.

The proof follows `Cert4A.Sound`. On the strip every right side is affine in `s`, since
`k s - 1` keeps its sign for each `k ≤ 7`, so with `s = α (2/5) + β (11/24)` each right side is
`α` times its value at `2/5` plus `β` times its value at `11/24`, and so is the target.
-/

@[expose] public section

namespace Erdos361.Certificates.T3Pairs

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
    (rows.map fun r => ((r.weight : ℝ) / scale) * (coeff r t : ℝ)).sum =
      (load t rows : ℝ) / scale := by
  induction rows with
  | nil => simp [load]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, load, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

/-- The cost at one endpoint, divided by `120` and the common denominator, is the weighted sum
of the right sides there. -/
theorem cost_div (rows : List Row) (scale s : ℕ) :
    (rows.map fun r => ((r.weight : ℝ) / scale) * ((rhs s r.family r.word.length : ℝ) / 120)).sum =
      (cost s rows : ℝ) / (120 * scale) := by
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
theorem sum_map_eq_sum_count {w : List ℕ} {L : Finset ℕ} (hw : ∀ x ∈ w, x ∈ L) (f : ℕ → ℝ) :
    (w.map f).sum = ∑ x ∈ L, (w.count x : ℝ) * f x := by
  classical
  rw [Finset.sum_list_map_count w f]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (fun x hx => hw x (List.mem_toFinset.mp hx)) fun x _ hx => ?_
  rw [List.count_eq_zero_of_not_mem (by simpa using hx), Nat.cast_zero, zero_mul]

/-- The weights `α = (11/24 - s) · 120/7` and `β = (s - 2/5) · 120/7` of the two endpoints. -/
theorem endpoint_weights {s : ℝ} (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24) :
    0 ≤ (11 / 24 - s) * (120 / 7) ∧ 0 ≤ (s - 2 / 5) * (120 / 7) ∧
      (11 / 24 - s) * (120 / 7) + (s - 2 / 5) * (120 / 7) = 1 ∧
      (11 / 24 - s) * (120 / 7) * (2 / 5) + (s - 2 / 5) * (120 / 7) * (11 / 24) = s :=
  ⟨by nlinarith, by nlinarith, by ring, by ring⟩

/-- The right side of a packing row at a cutoff of the strip. -/
theorem rhs_pack {s : ℝ} (k : ℕ) :
    (11 / 24 - s) * (120 / 7) * ((Kernel.rhs 48 .pack k : ℝ) / 120) +
        (s - 2 / 5) * (120 / 7) * ((Kernel.rhs 55 .pack k : ℝ) / 120) = s := by
  norm_num [Kernel.rhs]
  ring

/-- The right side of a tail row at a cutoff of the strip. -/
theorem rhs_tail {s : ℝ} {k : ℕ} (h2 : 2 ≤ k) (h7 : k ≤ 7) :
    (11 / 24 - s) * (120 / 7) * ((Kernel.rhs 48 .tail k : ℝ) / 120) +
        (s - 2 / 5) * (120 / 7) * ((Kernel.rhs 55 .tail k : ℝ) / 120) = k * s - 11 / 20 := by
  interval_cases k <;> norm_num [Kernel.rhs] <;> ring

/-- The right side of a zero-class row at a cutoff of the strip: `k s - 1` keeps its sign for
each `k ≤ 7`. -/
theorem rhs_zero {s : ℝ} (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24) {k : ℕ} (h1 : 1 ≤ k)
    (h7 : k ≤ 7) :
    (11 / 24 - s) * (120 / 7) * ((Kernel.rhs 48 .zero k : ℝ) / 120) +
        (s - 2 / 5) * (120 / 7) * ((Kernel.rhs 55 .zero k : ℝ) / 120) =
      s + max 0 (k * s - 1) := by
  rcases le_or_gt k 2 with hk | hk
  · rw [max_eq_left (by
      have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
      nlinarith)]
    interval_cases k <;> norm_num [Kernel.rhs] <;> ring
  · rw [max_eq_right (by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith)]
    interval_cases k <;> norm_num [Kernel.rhs] <;> ring

/-- A word of labels, as a function on its positions with values in `ZMod e`. -/
def word (w : List ℕ) : Fin w.length → ZMod e := fun i => (w[i.1] : ZMod e)

omit [NeZero e] in
/-- The masses of a word of labels. -/
theorem sum_word (μ : ZMod e → ℝ) (w : List ℕ) :
    ∑ i, μ (word w i) = (w.map fun x : ℕ => μ x).sum :=
  Fin.sum_univ_fun_getElem w fun x => μ x

omit [NeZero e] in
/-- The sum of a word of labels. -/
theorem sum_word_eq (w : List ℕ) : ∑ i, word (e := e) w i = (Kernel.sum w : ZMod e) := by
  rw [Kernel.sum_eq, Nat.cast_list_sum]
  exact Fin.sum_univ_fun_getElem w fun x => (x : ZMod e)

/-- Every row that passes `rowOK` holds for masses that satisfy the hypotheses of its family,
with its right side written through the two endpoints. -/
theorem row_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {μ : ZMod e → ℝ} {s : ℝ} (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24)
    (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 11 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1))
    {r : Row} (hr : Kernel.rowOK e bn (labels C) (labels Q) r = true) :
    ∑ t ∈ (0 :: labels Q).toFinset, (Kernel.coeff r t : ℝ) * μ t ≤
      (11 / 24 - s) * (120 / 7) * ((Kernel.rhs 48 r.family r.word.length : ℝ) / 120) +
        (s - 2 / 5) * (120 / 7) * ((Kernel.rhs 55 r.family r.word.length : ℝ) / 120) := by
  obtain ⟨family, w, weight⟩ := r
  -- A word over the labels of `Π` lies in `Π`, and its masses are a sum over `0 :: Π`.
  have hwQ : (∀ x ∈ w, x ∈ labels Q) → ∀ i, word w i ∈ Q := fun h i =>
    natCast_mem_of_mem_labels (h _ (List.getElem_mem _))
  have hsum : (∀ x ∈ w, x ∈ labels Q) →
      ∑ t ∈ (0 :: labels Q).toFinset, (w.count t : ℝ) * μ t = ∑ i, μ (word w i) := fun h => by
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
    have hP' : μ u ≤ s := by
      refine hP _ ?_
      rcases List.mem_cons.mp hu with rfl | hu
      · simp
      · exact Finset.mem_insert_of_mem (natCast_mem_of_mem_labels hu)
    simp only [Kernel.coeff, Kernel.count_eq]
    rw [← sum_map_eq_sum_count (L := (0 :: labels Q).toFinset) fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact List.mem_toFinset.mpr hu, rhs_pack]
    simpa using hP'
  | tail =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, hw⟩, hc⟩ := hr
    have hc' := natCast_mem_of_mem_labels hc
    rw [Kernel.natCast_reflect, hb, ← sum_word_eq] at hc'
    simp only [Kernel.coeff, Kernel.count_eq]
    rw [hsum hw, rhs_tail h1 h2]
    exact hii _ _ h1 h2 (hwQ hw) hc'
  | zero =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, hw⟩, hb'⟩ := hr
    simp only [Kernel.coeff, Kernel.count_eq, cond_beq, Nat.add_eq, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [hsum hw, rhs_zero hlo hhi h1 h2]
    have h0 : ∑ t ∈ (0 :: labels Q).toFinset, (((if t = 0 then 1 else 0 : ℕ) : ℝ) * μ t) =
        μ 0 := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht => by simp [ht]]
      simp
    rw [h0]
    linarith [hiii _ _ h1 h2 (hwQ hw) (htarget hb')]

/-- A branch certificate with valid rows and full loads bounds the objective of its branch by the
interpolation of its weighted right sides at the two endpoints. -/
theorem branch_dual {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {br : Branch} (hbr : branchOK e bn (labels C) br = true) (hlabels : br.labels = labels Q)
    (h0Q : (0 : ZMod e) ∉ Q) {μ : ZMod e → ℝ} {s : ℝ} (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24)
    (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 11 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    μ 0 + ∑ r ∈ Q, μ r ≤ (11 / 24 - s) * (120 / 7) * ((Kernel.cost 48 br.rows : ℝ) /
      (120 * br.scale)) + (s - 2 / 5) * (120 / 7) * ((Kernel.cost 55 br.rows : ℝ) /
      (120 * br.scale)) := by
  classical
  simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hbr
  obtain ⟨⟨⟨⟨hscale, hrows⟩, hloads⟩, -⟩, -⟩ := hbr
  rw [hlabels] at hrows hloads
  obtain ⟨hα, hβ, -, -⟩ := endpoint_weights hlo hhi
  set α := (11 / 24 - s) * (120 / 7) with hαdef
  set β := (s - 2 / 5) * (120 / 7) with hβdef
  -- The objective is the total mass of the variables `0 :: Π`.
  have hobj : μ 0 + ∑ r ∈ Q, μ r = ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod e) := by
    have h0 : (0 : ℕ) ∉ (labels Q).toFinset := fun h =>
      h0Q (by simpa using natCast_mem_of_mem_labels (List.mem_toFinset.mp h))
    rw [List.toFinset_cons, Finset.sum_insert h0, toFinset_labels,
      Finset.sum_image fun x _ y _ h => ZMod.val_injective e h, Nat.cast_zero]
    simp only [ZMod.natCast_zmod_val]
  have hscale' : (0 : ℝ) < br.scale := by exact_mod_cast hscale
  have hdual : ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod e) ≤ (br.rows.map fun r =>
      ((r.weight : ℝ) / br.scale) * (α * ((Kernel.rhs 48 r.family r.word.length : ℝ) / 120) +
        β * ((Kernel.rhs 55 r.family r.word.length : ℝ) / 120))).sum :=
    sum_le_of_dual_finset br.rows (0 :: labels Q).toFinset (fun r => (r.weight : ℝ) / br.scale)
      (fun r t => (Kernel.coeff r t : ℝ))
      (fun r => α * ((Kernel.rhs 48 r.family r.word.length : ℝ) / 120) +
        β * ((Kernel.rhs 55 r.family r.word.length : ℝ) / 120))
      (fun t => μ (t : ZMod e)) (fun t _ => hμ _) (fun r _ => by positivity)
      (fun r hr => row_sound hb hlo hhi hP hii hiii (hrows r hr)) fun t ht => by
        rw [Kernel.load_div, le_div_iff₀ hscale', one_mul]
        exact_mod_cast hloads t (List.mem_toFinset.mp ht)
  have hsplit : (br.rows.map fun r =>
      ((r.weight : ℝ) / br.scale) * (α * ((Kernel.rhs 48 r.family r.word.length : ℝ) / 120) +
        β * ((Kernel.rhs 55 r.family r.word.length : ℝ) / 120))).sum =
      α * ((Kernel.cost 48 br.rows : ℝ) / (120 * br.scale)) +
        β * ((Kernel.cost 55 br.rows : ℝ) / (120 * br.scale)) := by
    clear hdual hrows hloads
    induction br.rows with
    | nil => simp [Kernel.cost]
    | cons r rs ih =>
      rw [List.map_cons, List.sum_cons, ih, Kernel.cost, Kernel.cost, Nat.add_eq, Nat.mul_eq,
        Nat.add_eq, Nat.mul_eq]
      push_cast
      ring
  rw [hsplit] at hdual
  rw [hobj]
  exact hdual

/-- A branch certificate that passes `branchOK` bounds the objective of its branch by
`(3s - 1/2)/7` at every cutoff of the strip. -/
theorem branchOK_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {br : Branch} (hbr : branchOK e bn (labels C) br = true) (hlabels : br.labels = labels Q)
    (h0Q : (0 : ZMod e) ∉ Q) {μ : ZMod e → ℝ} {s : ℝ} (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24)
    (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 11 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ (3 * s - 1 / 2) / 7 := by
  have hdual := branch_dual hb hbr hlabels h0Q hlo hhi hμ hP hii hiii
  simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hbr
  obtain ⟨⟨⟨⟨hscale, -⟩, -⟩, hcostL⟩, hcostR⟩ := hbr
  obtain ⟨hα, hβ, -, -⟩ := endpoint_weights hlo hhi
  have hscale' : (0 : ℝ) < br.scale := by exact_mod_cast hscale
  have hcL : (Kernel.cost 48 br.rows : ℝ) ≤ 12 * (e * br.scale) := by exact_mod_cast hcostL
  have hcR : (Kernel.cost 55 br.rows : ℝ) ≤ 15 * (e * br.scale) := by exact_mod_cast hcostR
  have hL : (Kernel.cost 48 br.rows : ℝ) / (120 * br.scale) ≤ e / 10 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hR : (Kernel.cost 55 br.rows : ℝ) / (120 * br.scale) ≤ e / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_neZero e
  rw [div_le_iff₀ he]
  have h₁ := mul_le_mul_of_nonneg_left hL hα
  have h₂ := mul_le_mul_of_nonneg_left hR hβ
  have h₃ : (11 / 24 - s) * (120 / 7) * (e / 10) + (s - 2 / 5) * (120 / 7) * (e / 8) =
      (3 * s - 1 / 2) / 7 * e := by
    ring
  linarith

/-- A branch certificate that passes `branchOK` and the quarter cost test bounds the objective of
its branch by `s/4` at every cutoff of the strip. -/
theorem branchQuarter_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b)
    {C Q : Finset (ZMod e)} {br : Branch} (hbr : branchOK e bn (labels C) br = true)
    (hq : Nat.ble (Nat.mul 4 (Kernel.cost 55 br.rows)) (Nat.mul 55 (Nat.mul e br.scale)) = true)
    (hlabels : br.labels = labels Q) (h0Q : (0 : ZMod e) ∉ Q) {μ : ZMod e → ℝ} {s : ℝ}
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 11 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ s / 4 := by
  have hdual := branch_dual hb hbr hlabels h0Q hlo hhi hμ hP hii hiii
  simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hbr hq
  obtain ⟨⟨⟨⟨hscale, -⟩, -⟩, hcostL⟩, -⟩ := hbr
  obtain ⟨hα, hβ, -, -⟩ := endpoint_weights hlo hhi
  have hscale' : (0 : ℝ) < br.scale := by exact_mod_cast hscale
  have hcL : (Kernel.cost 48 br.rows : ℝ) ≤ 12 * (e * br.scale) := by exact_mod_cast hcostL
  have hcR : 4 * (Kernel.cost 55 br.rows : ℝ) ≤ 55 * (e * br.scale) := by exact_mod_cast hq
  have hL : (Kernel.cost 48 br.rows : ℝ) / (120 * br.scale) ≤ e / 10 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hR : (Kernel.cost 55 br.rows : ℝ) / (120 * br.scale) ≤ 55 * e / 480 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_neZero e
  rw [div_le_iff₀ he]
  have h₁ := mul_le_mul_of_nonneg_left hL hα
  have h₂ := mul_le_mul_of_nonneg_left hR hβ
  have h₃ : (11 / 24 - s) * (120 / 7) * (e / 10) + (s - 2 / 5) * (120 / 7) * (55 * e / 480) =
      s / 4 * e := by
    ring
  linarith

/-- Blocks that list the cores of `Kernel.cores` and pass `blockOK` bound the objective of every
branch of the index by `(3s - 1/2)/7` at every cutoff of the strip. -/
theorem bound_of_blocks {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {blocks : List Block}
    (hcores : blocks.map Block.core = Kernel.cores e bn)
    (hok : blocks.all (blockOK e bn) = true) {C Q : Finset (ZMod e)} {μ : ZMod e → ℝ} {s : ℝ}
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24) (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => b - c)) (hQ : Disjoint Q (C.image fun c => b - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 11 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ (3 * s - 1 / 2) / 7 := by
  subst hb
  have hcore : labels C ∈ blocks.map Block.core := hcores ▸ labels_mem_cores h0 hcard hC
  obtain ⟨blk, hblk, hcore⟩ := List.mem_map.mp hcore
  have hblk' := List.all_eq_true.mp hok blk hblk
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk'
  obtain ⟨hlist, hbranches⟩ := hblk'
  rw [hcore] at hlist hbranches
  have hmem : labels Q ∈ blk.branches.map Branch.labels := hlist ▸ labels_mem_allowed hQ h0Q
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  exact branchOK_sound rfl (hbranches br hbr) hlabels h0Q hlo hhi hμ hP hii hiii

/-- Blocks that pass `blockOK` and `quarterOK` bound the objective of every branch of the index
by `s/4` at every cutoff of the strip. -/
theorem quarter_of_blocks {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {blocks : List Block}
    (hcores : blocks.map Block.core = Kernel.cores e bn)
    (hok : blocks.all (blockOK e bn) = true) (hq : blocks.all (quarterOK e) = true)
    {C Q : Finset (ZMod e)} {μ : ZMod e → ℝ} {s : ℝ}
    (hlo : 2 / 5 ≤ s) (hhi : s ≤ 11 / 24) (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => b - c)) (hQ : Disjoint Q (C.image fun c => b - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 11 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ s / 4 := by
  subst hb
  have hcore : labels C ∈ blocks.map Block.core := hcores ▸ labels_mem_cores h0 hcard hC
  obtain ⟨blk, hblk, hcore⟩ := List.mem_map.mp hcore
  have hblk' := List.all_eq_true.mp hok blk hblk
  have hqblk := List.all_eq_true.mp (List.all_eq_true.mp hq blk hblk)
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk'
  obtain ⟨hlist, hbranches⟩ := hblk'
  rw [hcore] at hlist hbranches
  have hmem : labels Q ∈ blk.branches.map Branch.labels := hlist ▸ labels_mem_allowed hQ h0Q
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  exact branchQuarter_sound rfl (hbranches br hbr) (hqblk br hbr) hlabels h0Q hlo hhi hμ hP hii
    hiii

end Erdos361.Certificates.T3Pairs
