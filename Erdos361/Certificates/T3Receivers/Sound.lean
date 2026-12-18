module

public import Erdos361.Certificates.T3Pairs.Sound
public import Erdos361.Certificates.T3Receivers.Checker
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness of the checker of the T3 receiver certificate

`bound_of_blocks`: if the blocks of an index `e` list the cores of `Kernel.cores` and pass
`blockOK`, then every branch `(C, Π)` of that index has objective at most `s/4` at every cutoff
`0 < s ≤ 4/9`: nonnegative masses `μ` that satisfy the rows (P), (ii) and (iii) of the branch have
`(μ 0 + ∑_{r ∈ Π} μ r)/e ≤ s/4`.

Every right side over `s` is nondecreasing in `s`: `(k + 1) - 1/s`, `1 + (k - 1/s)_+` and `1`. So
each right side is at most `s` times its value over `s` at `4/9`, which the checker sums. The
labels and words are those of `Erdos361.Certificates.T3Pairs.Sound`.
-/

@[expose] public section

namespace Erdos361.Certificates.T3Receivers

open T3Pairs (labels mem_labels lt_of_mem_labels natCast_mem_of_mem_labels
  mem_labels_of_natCast_mem labels_pairwise length_labels toFinset_labels sublist_of_subset
  sum_map_eq_sum_count word sum_word)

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

/-- The weighted right sides over `s` at `4/9`, divided by `4` and the common denominator. -/
theorem cost_div (rows : List Row) (scale : ℕ) :
    (rows.map fun r => ((r.weight : ℝ) / scale) *
        (((rhsPos r.family r.word.length : ℝ) - rhsNeg r.family) / 4)).sum =
      ((costPos rows : ℝ) - costNeg rows) / (4 * scale) := by
  induction rows with
  | nil => simp [costPos, costNeg]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, costPos, costNeg, Nat.add_eq, Nat.mul_eq, Nat.add_eq,
      Nat.mul_eq]
    push_cast
    ring

end Kernel

variable {e : ℕ} [NeZero e]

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

omit [NeZero e] in
/-- The sum of a word of labels. -/
theorem sum_word_eq (w : List ℕ) : ∑ i, word (e := e) w i = (Kernel.sum w : ZMod e) := by
  rw [Kernel.sum_eq, Nat.cast_list_sum]
  exact Fin.sum_univ_fun_getElem w fun x => (x : ZMod e)

/-- Every row that passes `rowOK` holds for masses that satisfy the hypotheses of its family,
with its right side at most `s` times its value over `s` at `4/9`. -/
theorem row_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {μ : ZMod e → ℝ} {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 4 / 9)
    (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + s)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1))
    {r : Row} (hr : Kernel.rowOK e bn (labels C) (labels Q) r = true) :
    ∑ t ∈ (0 :: labels Q).toFinset, (Kernel.coeff r t : ℝ) * μ t ≤
      s * (((Kernel.rhsPos r.family r.word.length : ℝ) - Kernel.rhsNeg r.family) / 4) := by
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
      exact List.mem_toFinset.mpr hu]
    norm_num [Kernel.rhsPos, Kernel.rhsNeg]
    exact hP'
  | tail =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨h1, hw⟩, hc⟩ := hr
    have hc' := natCast_mem_of_mem_labels hc
    rw [Kernel.natCast_reflect, hb, ← sum_word_eq] at hc'
    simp only [Kernel.coeff, Kernel.count_eq]
    rw [hsum hw]
    have h := hii _ _ h1 (hwQ hw) hc'
    simp only [Kernel.rhsPos, Kernel.rhsNeg, Nat.mul_eq, Nat.succ_eq_add_one]
    push_cast
    linarith
  | zero =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨h1, hw⟩, hb'⟩ := hr
    simp only [Kernel.coeff, Kernel.count_eq, cond_beq, Nat.add_eq, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [hsum hw]
    have h0 : ∑ t ∈ (0 :: labels Q).toFinset, (((if t = 0 then 1 else 0 : ℕ) : ℝ) * μ t) =
        μ 0 := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht => by simp [ht]]
      simp
    rw [h0]
    have h := hiii _ _ h1 (hwQ hw) (htarget hb')
    -- The excess `(k s - 1)_+` is at most `s (4k - 9)_+ / 4`, since `9 s/4 ≤ 1`.
    have hmax :
        max 0 ((w.length : ℝ) * s - 1) ≤ s * ((Nat.sub (Nat.mul 4 w.length) 9 : ℕ) / 4) := by
      rcases le_or_gt 9 (4 * w.length) with hk | hk
      · rw [show Nat.sub (Nat.mul 4 w.length) 9 = 4 * w.length - 9 from rfl, Nat.cast_sub hk]
        push_cast
        refine max_le (by
          have : (9 : ℝ) ≤ 4 * w.length := by exact_mod_cast hk
          nlinarith) (by nlinarith)
      · rw [show Nat.sub (Nat.mul 4 w.length) 9 = 4 * w.length - 9 from rfl,
          Nat.sub_eq_zero_of_le hk.le]
        have : (w.length : ℝ) ≤ 2 := by
          have : w.length ≤ 2 := by omega
          exact_mod_cast this
        rw [max_eq_left (by nlinarith)]
        simp
    simp only [Kernel.rhsPos, Kernel.rhsNeg, Nat.add_eq]
    push_cast
    linarith

/-- A branch certificate that passes `branchOK` bounds the objective of its branch by `s/4` at
every cutoff `0 < s ≤ 4/9`. -/
theorem branchOK_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {br : Branch} (hbr : branchOK e bn (labels C) br = true) (hlabels : br.labels = labels Q)
    (h0Q : (0 : ZMod e) ∉ Q) {μ : ZMod e → ℝ} {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 4 / 9)
    (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + s)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ s / 4 := by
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
  have hscale' : (0 : ℝ) < br.scale := by exact_mod_cast hscale
  have hdual := sum_le_of_dual_finset br.rows (0 :: labels Q).toFinset
    (fun r => (r.weight : ℝ) / br.scale) (fun r t => (Kernel.coeff r t : ℝ))
    (fun r => s * (((Kernel.rhsPos r.family r.word.length : ℝ) - Kernel.rhsNeg r.family) / 4))
    (fun t => μ (t : ZMod e)) (fun t _ => hμ _) (fun r _ => by positivity)
    (fun r hr => row_sound hb hs0 hs hP hii hiii (hrows r hr)) fun t ht => by
      rw [Kernel.load_div, le_div_iff₀ hscale', one_mul]
      exact_mod_cast hloads t (List.mem_toFinset.mp ht)
  have hsplit : (br.rows.map fun r => (r.weight : ℝ) / br.scale *
      (s * (((Kernel.rhsPos r.family r.word.length : ℝ) - Kernel.rhsNeg r.family) / 4))).sum =
      s * (((Kernel.costPos br.rows : ℝ) - Kernel.costNeg br.rows) / (4 * br.scale)) := by
    rw [← Kernel.cost_div, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    ring
  rw [hsplit, ← hobj] at hdual
  have hc : (Kernel.costPos br.rows : ℝ) ≤ e * br.scale + Kernel.costNeg br.rows := by
    exact_mod_cast hcost
  have hq : ((Kernel.costPos br.rows : ℝ) - Kernel.costNeg br.rows) / (4 * br.scale) ≤ e / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_neZero e
  rw [div_le_iff₀ he]
  nlinarith [mul_le_mul_of_nonneg_left hq hs0.le]

/-- Blocks that list the cores of `Kernel.cores` and pass `blockOK` bound the objective of every
branch of the index by `s/4` at every cutoff `0 < s ≤ 4/9`. -/
theorem bound_of_blocks {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {blocks : List Block}
    (hcores : blocks.map Block.core = Kernel.cores e bn)
    (hok : blocks.all (blockOK e bn) = true) {C Q : Finset (ZMod e)} {μ : ZMod e → ℝ} {s : ℝ}
    (hs0 : 0 < s) (hs : s ≤ 4 / 9) (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => b - c)) (hQ : Disjoint Q (C.image fun c => b - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ Q) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + s)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ∈ Q) →
      ∑ i, w i = b → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ s / 4 := by
  subst hb
  have hcore : labels C ∈ blocks.map Block.core := hcores ▸ labels_mem_cores h0 hcard hC
  obtain ⟨blk, hblk, hcore⟩ := List.mem_map.mp hcore
  have hblk' := List.all_eq_true.mp hok blk hblk
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk'
  obtain ⟨hlist, hbranches⟩ := hblk'
  rw [hcore] at hlist hbranches
  have hmem : labels Q ∈ blk.branches.map Branch.labels := hlist ▸ labels_mem_allowed hQ h0Q
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  exact branchOK_sound rfl (hbranches br hbr) hlabels h0Q hs0 hs hμ hP hii hiii

end Erdos361.Certificates.T3Receivers
