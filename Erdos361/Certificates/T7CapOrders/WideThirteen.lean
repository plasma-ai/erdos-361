module

public import Erdos361.Certificates.T7CapOrders.Checker
public import Erdos361.Certificates.T7CapOrders.Rows
public import Mathlib.Basic.Real.Basic
import Erdos361.Certificates.Dual
import Erdos361.Certificates.T7CapOrders.Blocks
import Erdos361.Certificates.T7CapOrders.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The order-thirteen receiver at tail height 37/80

The checked order-thirteen duals also pass at the wider receiver parameters: packing
bound `23/60`, tail height `37/80` and the same dense-zero bound `19/60`.
The support, rows and loads are those of `blocks13_ok`. Only the costs change.
-/

@[expose] public section

namespace Erdos361.Certificates.T7CapOrders

/-- Order-thirteen receiver rows with zero as the lower bound on the least scale. -/
structure WideThirteenRows (C Q : Finset (ZMod 13)) (μ : ZMod 13 → ℝ) : Prop where
  pack : ∀ r ∈ insert 0 Q, μ r ≤ 23 / 60
  dense : μ 0 ≤ 19 / 60
  tail : ∀ (k : ℕ) (w : Fin k → ZMod 13), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
    12 - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ (k : ℝ) * (23 / 60) - 1 + 37 / 80
  zero : ∀ (k : ℕ) (w : Fin k → ZMod 13), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
    ∑ i, w i = 12 → μ 0 + ∑ i, μ (w i) ≤
      23 / 60 + max 0 ((k : ℝ) * (23 / 60) - 1) + (37 / 80 - 23 / 60)
  receiver : ∀ (k : ℕ) (w : Fin k → ZMod 13), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
    ∑ i, w i = 12 → (∃ i, w i ∈ C) → ∑ i, μ (w i) ≤
      (k : ℝ) * (23 / 60) - 1 + (37 / 80 - 23 / 60) + max 0 (1 - ((k : ℝ) - 1) * (23 / 60))

namespace Kernel

/-- The widened right sides in units of `1/240`. -/
def wideRhs : Family → ℕ → ℕ
  | .pack, _ => 92
  | .dense, _ => 76
  | .tail, k => Nat.sub (Nat.mul 92 k) 129
  | .zero, k => cond (Nat.ble k 2) 111 (Nat.sub (Nat.mul 92 k) 129)
  | .receiver, k => cond (Nat.ble k 3) 111 (Nat.sub (Nat.mul 92 k) 221)

/-- The widened cost times the common denominator of the multipliers. -/
def wideCost : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (wideRhs r.family r.word.length)) (wideCost rs)

private theorem wideCost_div (rows : List Row) (scale : ℕ) :
    (rows.map fun r => ((r.weight : ℝ) / scale) * ((wideRhs r.family r.word.length : ℝ) / 240)).sum =
      (wideCost rows : ℝ) / (240 * scale) := by
  induction rows with
  | nil => simp [wideCost]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, wideCost, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

private theorem realLoad_div (rows : List Row) (scale t : ℕ) :
    (rows.map fun r => ((r.weight : ℝ) / scale) * (coeff r t : ℝ)).sum =
      (load t rows : ℝ) / scale := by
  induction rows with
  | nil => simp [load]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, load, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

end Kernel

private theorem wideRhs_tail {k : ℕ} (h1 : 2 ≤ k) (_h2 : k ≤ 8) :
    (Kernel.wideRhs .tail k : ℝ) / 240 = (k : ℝ) * (23 / 60) - 1 + 37 / 80 := by
  change ((92 * k - 129 : ℕ) : ℝ) / 240 = _
  rw [Nat.cast_sub (show 129 ≤ 92 * k by omega)]
  push_cast
  ring

private theorem wideRhs_zero {k : ℕ} (_h1 : 1 ≤ k) (h2 : k ≤ 8) :
    (Kernel.wideRhs .zero k : ℝ) / 240 =
      23 / 60 + max 0 ((k : ℝ) * (23 / 60) - 1) + (37 / 80 - 23 / 60) := by
  change (↑(cond (Nat.ble k 2) 111 (92 * k - 129) : ℕ) : ℝ) / 240 = _
  simp only [Bool.cond_eq_ite, Nat.ble_eq]
  by_cases h : k ≤ 2
  · rw [ite_eq_left h, max_eq_left (by
      have h' : (k : ℝ) ≤ 2 := Nat.cast_le.mpr h
      linarith only [h'])]
    norm_num
  · have h' : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    rw [ite_eq_right h, max_eq_right (by linarith only [h'])]
    exact (wideRhs_tail (by omega) h2).trans (by ring)

private theorem wideRhs_receiver {k : ℕ} (_h1 : 2 ≤ k) (_h2 : k ≤ 8) :
    (Kernel.wideRhs .receiver k : ℝ) / 240 =
      (k : ℝ) * (23 / 60) - 1 + (37 / 80 - 23 / 60) + max 0 (1 - ((k : ℝ) - 1) * (23 / 60)) := by
  change (↑(cond (Nat.ble k 3) 111 (92 * k - 221) : ℕ) : ℝ) / 240 = _
  simp only [Bool.cond_eq_ite, Nat.ble_eq]
  by_cases h : k ≤ 3
  · have h' : (k : ℝ) ≤ 3 := Nat.cast_le.mpr h
    rw [ite_eq_left h, max_eq_right (by linarith only [h'])]
    push_cast
    ring
  · have h' : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    rw [ite_eq_right h, max_eq_left (by linarith only [h']), Nat.cast_sub (show 221 ≤ 92 * k by omega)]
    push_cast
    ring

set_option maxRecDepth 8192 in
private theorem wideRow_sound {C Q : Finset (ZMod 13)} {μ : ZMod 13 → ℝ}
    (hrows : WideThirteenRows C Q μ) {r : Row}
    (hr : Kernel.rowOK 13 12 (labels C) (labels Q) r = true) :
    ∑ t ∈ (0 :: labels Q).toFinset, (Kernel.coeff r t : ℝ) * μ t ≤
      (Kernel.wideRhs r.family r.word.length : ℝ) / 240 := by
  obtain ⟨family, w, weight⟩ := r
  have hwQ : (∀ x ∈ w, x ∈ labels Q) → ∀ i, word w i ∈ Q := fun h i =>
    natCast_mem_of_mem_labels (h _ (List.getElem_mem _))
  have hsum : (∀ x ∈ w, x ∈ labels Q) →
      ∑ t ∈ (0 :: labels Q).toFinset, (w.count t : ℝ) * μ t = ∑ i, μ (word w i) := fun h => by
    rw [sum_word, sum_map_eq_sum_count (L := (0 :: labels Q).toFinset) fun x hx => by simp [h x hx]]
  have htarget : Nat.beq (Nat.mod (Kernel.sum w) 13) 12 = true → ∑ i, word (e := 13) w i = 12 :=
    fun h => by
      rw [sum_word_eq, ← ZMod.natCast_mod]
      exact congrArg _ (Nat.eq_of_beq_eq_true h)
  have hsingle {u : ℕ} (hu : u ∈ 0 :: labels Q) :
      ∑ t ∈ (0 :: labels Q).toFinset, (([u] : List ℕ).count t : ℝ) * μ t = μ u := by
    rw [← sum_map_eq_sum_count (L := (0 :: labels Q).toFinset) fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact List.mem_toFinset.mpr hu]
    simp
  cases family with
  | pack =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Kernel.mem_iff] at hr
    obtain ⟨hlen, hmem⟩ := hr
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu := hmem u (List.mem_singleton_self u)
    change ∑ t ∈ (0 :: labels Q).toFinset, ((Kernel.count t [u] : ℕ) : ℝ) * μ t ≤
      ((92 : ℕ) : ℝ) / 240
    simp only [Kernel.count_eq]
    rw [hsingle hu, show ((92 : ℕ) : ℝ) / 240 = 23 / 60 by norm_num]
    have h := hrows.pack u (by
      rcases List.mem_cons.mp hu with rfl | h
      · simp
      · exact Finset.mem_insert_of_mem (natCast_mem_of_mem_labels h))
    exact h
  | dense =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hr
    obtain ⟨⟨_, hlen⟩, hmem⟩ := hr
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu : u = 0 := hmem u (List.mem_singleton_self u)
    subst u
    change ∑ t ∈ (0 :: labels Q).toFinset, ((Kernel.count t [0] : ℕ) : ℝ) * μ t ≤
      ((76 : ℕ) : ℝ) / 240
    simp only [Kernel.count_eq]
    rw [hsingle List.mem_cons_self, Nat.cast_zero,
      show ((76 : ℕ) : ℝ) / 240 = 19 / 60 by norm_num]
    exact hrows.dense
  | tail =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Kernel.mem_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, hw⟩, hc⟩ := hr
    have hc' := natCast_mem_of_mem_labels hc
    rw [Kernel.natCast_reflect, ← sum_word_eq] at hc'
    simp only [Kernel.coeff, Kernel.count_eq, hsum hw]
    rw [wideRhs_tail h1 h2]
    exact hrows.tail _ _ (by omega) h2 (hwQ hw) hc'
  | zero =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Kernel.mem_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, hw⟩, hb⟩ := hr
    simp only [Kernel.coeff, Kernel.count_eq, Bool.cond_eq_ite, Nat.beq_eq, Nat.add_eq, Nat.cast_add, add_mul,
      Finset.sum_add_distrib, hsum hw]
    have h0 : ∑ t ∈ (0 :: labels Q).toFinset, (((if t = 0 then 1 else 0 : ℕ) : ℝ) * μ t) = μ 0 := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht => by simp [ht]]
      simp
    rw [h0, wideRhs_zero h1 h2]
    linarith [hrows.zero _ _ h1 h2 (hwQ hw) (htarget hb)]
  | receiver =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.any_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨⟨h1, h2⟩, hw⟩, hb⟩, x, hx, hxC⟩ := hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [Kernel.coeff, Kernel.count_eq, hsum hw]
    rw [wideRhs_receiver h1 h2]
    exact hrows.receiver _ _ h1 h2 (hwQ hw) (htarget hb)
      ⟨⟨i, by omega⟩, natCast_mem_of_mem_labels hxC⟩

/-- The order-thirteen certificate bounds every receiver branch at the wider parameters. -/
theorem wideThirteen_bound (C Q : Finset (ZMod 13)) (μ : ZMod 13 → ℝ) (h0 : 0 ∈ C)
    (hcard : 2 * C.card + 1 = 13) (hC : Disjoint C (C.image fun c => 12 - c))
    (hQ : Disjoint Q (C.image fun c => 12 - c)) (h0Q : 0 ∉ Q)
    (hμ : ∀ r, 0 ≤ μ r) (hrows : WideThirteenRows C Q μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / 13 ≤ 1 / 12 := by
  classical
  have hwide : blocks13.all (fun blk => blk.branches.all fun br =>
      Nat.ble (Kernel.wideCost br.rows) (Nat.mul 260 br.scale)) = true := by decide +kernel
  have hc : labels C ∈ blocks13.map Block.core := blocks13_cores ▸ labels_mem_cores h0 hcard hC
  obtain ⟨blk, hblk, hcore⟩ := List.mem_map.mp hc
  have hblk' := List.all_eq_true.mp blocks13_ok blk hblk
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk'
  obtain ⟨hlist, hbranches⟩ := hblk'
  rw [hcore] at hlist hbranches
  have hmem : labels Q ∈ blk.branches.map Branch.labels := hlist ▸ labels_mem_allowed hQ h0Q
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  have hchecked := hbranches br hbr
  simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hchecked
  obtain ⟨⟨⟨hscale, hrowsOK⟩, hloads⟩, -⟩ := hchecked
  rw [hlabels] at hrowsOK hloads
  have hcost := List.all_eq_true.mp (List.all_eq_true.mp hwide blk hblk) br hbr
  have hcost' : (Kernel.wideCost br.rows : ℝ) ≤ 260 * br.scale := by
    exact_mod_cast Nat.le_of_ble_eq_true hcost
  have hobj : μ 0 + ∑ r ∈ Q, μ r = ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod 13) := by
    have hzero : (0 : ℕ) ∉ (labels Q).toFinset := fun h =>
      h0Q (by simpa using natCast_mem_of_mem_labels (List.mem_toFinset.mp h))
    rw [List.toFinset_cons, Finset.sum_insert hzero, toFinset_labels,
      Finset.sum_image fun x _ y _ h => ZMod.val_injective 13 h, Nat.cast_zero]
    simp only [ZMod.natCast_zmod_val]
  have hscale' : (0 : ℝ) < br.scale := by exact_mod_cast hscale
  have hdual : ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod 13) ≤ (br.rows.map fun r =>
      ((r.weight : ℝ) / br.scale) * ((Kernel.wideRhs r.family r.word.length : ℝ) / 240)).sum :=
    sum_le_of_dual_finset br.rows (0 :: labels Q).toFinset (fun r => (r.weight : ℝ) / br.scale)
      (fun r t => (Kernel.coeff r t : ℝ))
      (fun r => (Kernel.wideRhs r.family r.word.length : ℝ) / 240)
      (fun t => μ (t : ZMod 13)) (fun t _ => hμ _) (fun r _ => by positivity)
      (fun r hr => wideRow_sound hrows (hrowsOK r hr)) fun t ht => by
        rw [Kernel.realLoad_div, le_div_iff₀ hscale', one_mul]
        exact_mod_cast hloads t (List.mem_toFinset.mp ht)
  rw [Kernel.wideCost_div, le_div_iff₀ (by positivity)] at hdual
  rw [hobj, div_le_iff₀ (by norm_num)]
  nlinarith

end Erdos361.Certificates.T7CapOrders
