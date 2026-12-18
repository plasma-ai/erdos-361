module

public import Mathlib.Basic.Real.Basic
public import Erdos361.Certificates.T7CapOrders.Checker
public import Erdos361.Certificates.T7CapOrders.Rows
import Erdos361.Certificates.T7CapOrders.Blocks
import Erdos361.Certificates.T7CapOrders.Sound
import Erdos361.Certificates.Dual
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The prime receivers at the right endpoint of row 22

The existing order-eleven and order-thirteen support duals certify the rows at cutoff 27/70,
least scale zero and tail height 15/32. The bound is 1/12, the left endpoint of the ramp.
-/

@[expose] public section

namespace Erdos361.Certificates.Row22Prime

open T7CapOrders

/-- Receiver rows weakened to the right endpoint. -/
structure PrimeRows (e : ℕ) (b : ZMod e) (C Q : Finset (ZMod e)) (μ : ZMod e → ℝ) : Prop where
  pack : ∀ r ∈ insert 0 Q, μ r ≤ 27 / 70
  dense11 : e = 11 → μ 0 ≤ 19 / 70
  dense13 : e = 13 → μ 0 ≤ 2 / 7
  tail : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
    b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * (27 / 70) - 1 + 15 / 32
  zero : ∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) → ∑ i, w i = b →
    μ 0 + ∑ i, μ (w i) ≤ 15 / 32 + max 0 ((k : ℝ) * (27 / 70) - 1)
  receiver : ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) → ∑ i, w i = b →
    (∃ i, w i ∈ C) → ∑ i, μ (w i) ≤ 15 / 32 + max 0 (((k : ℝ) - 1) * (27 / 70) - 1)

private def primeRhs (e : ℕ) : Family → ℕ → ℕ
  | .pack, _ => 432
  | .dense, _ => cond (Nat.beq e 11) 304 320
  | .tail, k => Nat.sub (Nat.add (Nat.mul 432 k) 525) 1120
  | .zero, k => Nat.add 525 (Nat.sub (Nat.mul 432 k) 1120)
  | .receiver, k => Nat.add 525 (Nat.sub (Nat.mul 432 (Nat.sub k 1)) 1120)

private def primeCost (e : ℕ) : List Row → ℕ
  | [] => 0
  | r :: rs => Nat.add (Nat.mul r.weight (primeRhs e r.family r.word.length)) (primeCost e rs)

private def primeBlockCostOK (e : ℕ) (blk : Block) : Bool :=
  blk.branches.all fun br => Nat.ble (Nat.mul 12 (primeCost e br.rows)) (Nat.mul 1120 (Nat.mul e br.scale))

set_option maxRecDepth 8192 in
private theorem primeRhs_tail (e : ℕ) {k : ℕ} (h₁ : 2 ≤ k) (h₂ : k ≤ 8) :
    (primeRhs e .tail k : ℝ) / 1120 = (k : ℝ) * (27 / 70) - 1 + 15 / 32 := by
  change ((432 * k + 525 - 1120 : ℕ) : ℝ) / 1120 = _
  interval_cases k <;> norm_num

set_option maxRecDepth 8192 in
private theorem primeRhs_zero (e : ℕ) {k : ℕ} (h₁ : 1 ≤ k) (h₂ : k ≤ 8) :
    (primeRhs e .zero k : ℝ) / 1120 = 15 / 32 + max 0 ((k : ℝ) * (27 / 70) - 1) := by
  change ((525 + (432 * k - 1120) : ℕ) : ℝ) / 1120 = _
  interval_cases k <;> norm_num [max_def]

set_option maxRecDepth 8192 in
private theorem primeRhs_receiver (e : ℕ) {k : ℕ} (h₁ : 2 ≤ k) (h₂ : k ≤ 8) :
    (primeRhs e .receiver k : ℝ) / 1120 = 15 / 32 + max 0 (((k : ℝ) - 1) * (27 / 70) - 1) := by
  change ((525 + (432 * (k - 1) - 1120) : ℕ) : ℝ) / 1120 = _
  interval_cases k <;> norm_num [max_def]

private theorem primeLoad_div (rows : List Row) (scale t : ℕ) :
    (rows.map fun r => ((r.weight : ℝ) / scale) * (Kernel.coeff r t : ℝ)).sum =
      (Kernel.load t rows : ℝ) / scale := by
  induction rows with
  | nil => simp [Kernel.load]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, Kernel.load, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

private theorem primeCost_div (e : ℕ) (rows : List Row) (scale : ℕ) :
    (rows.map fun r => ((r.weight : ℝ) / scale) * ((primeRhs e r.family r.word.length : ℝ) / 1120)).sum =
      (primeCost e rows : ℝ) / (1120 * scale) := by
  induction rows with
  | nil => simp [primeCost]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, primeCost, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

variable {e : ℕ} [NeZero e]

private theorem primeRow_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {μ : ZMod e → ℝ} (hrows : PrimeRows e b C Q μ) {r : Row}
    (hr : Kernel.rowOK e bn (labels C) (labels Q) r = true) :
    ∑ t ∈ (0 :: labels Q).toFinset, (Kernel.coeff r t : ℝ) * μ t ≤
      (primeRhs e r.family r.word.length : ℝ) / 1120 := by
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
  -- A one-label row on the zero label.
  have hzero (hw : w = [0]) : ∑ t ∈ (0 :: labels Q).toFinset, (w.count t : ℝ) * μ t = μ 0 := by
    subst hw
    rw [← sum_map_eq_sum_count (L := (0 :: labels Q).toFinset) fun x hx => by
      rw [List.mem_singleton.mp hx]
      simp]
    simp
  cases family with
  | pack =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Kernel.mem_iff] at hr
    obtain ⟨hlen, hmem⟩ := hr
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu := hmem u (List.mem_singleton_self u)
    have hP' : μ u ≤ 27 / 70 := by
      refine hrows.pack _ ?_
      rcases List.mem_cons.mp hu with rfl | hu
      · simp
      · exact Finset.mem_insert_of_mem (natCast_mem_of_mem_labels hu)
    simp only [Kernel.coeff, Kernel.count_eq]
    rw [← sum_map_eq_sum_count (L := (0 :: labels Q).toFinset) fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact List.mem_toFinset.mpr hu]
    show _ ≤ ((432 : ℕ) : ℝ) / 1120
    norm_num at hP' ⊢
    linarith
  | dense =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, List.all_eq_true]
      at hr
    obtain ⟨⟨he, hlen⟩, hmem⟩ := hr
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu : u = 0 := hmem u (List.mem_singleton_self u)
    subst hu
    simp only [Kernel.coeff, Kernel.count_eq]
    rw [hzero rfl]
    rcases he with rfl | rfl
    · show _ ≤ ((304 : ℕ) : ℝ) / 1120
      have := hrows.dense11 rfl
      norm_num at this ⊢
      linarith
    · show _ ≤ ((320 : ℕ) : ℝ) / 1120
      have := hrows.dense13 rfl
      norm_num at this ⊢
      linarith
  | tail =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, hw⟩, hc⟩ := hr
    have hc' := natCast_mem_of_mem_labels hc
    rw [Kernel.natCast_reflect, hb, ← sum_word_eq] at hc'
    simp only [Kernel.coeff, Kernel.count_eq]
    rw [hsum hw, primeRhs_tail e h1 h2]
    exact hrows.tail _ _ (by omega) h2 (hwQ hw) hc'
  | zero =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, hw⟩, hb'⟩ := hr
    simp only [Kernel.coeff, Kernel.count_eq, Bool.cond_eq_ite, Nat.beq_eq, Nat.add_eq, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [hsum hw, primeRhs_zero e h1 h2]
    have h0 : ∑ t ∈ (0 :: labels Q).toFinset, (((if t = 0 then 1 else 0 : ℕ) : ℝ) * μ t) =
        μ 0 := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp) fun t _ ht => by simp [ht]]
      simp
    rw [h0]
    linarith [hrows.zero _ _ h1 h2 (hwQ hw) (htarget hb')]
  | receiver =>
    simp only [Kernel.rowOK, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.any_eq_true,
      Kernel.mem_iff] at hr
    obtain ⟨⟨⟨⟨h1, h2⟩, hw⟩, hb'⟩, x, hx, hxC⟩ := hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [Kernel.coeff, Kernel.count_eq]
    rw [hsum hw, primeRhs_receiver e h1 h2]
    exact hrows.receiver _ _ h1 h2 (hwQ hw) (htarget hb')
      ⟨⟨i, by omega⟩, natCast_mem_of_mem_labels hxC⟩

private theorem primeBranch_sound {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {C Q : Finset (ZMod e)}
    {br : Branch} (hbr : branchOK e bn (labels C) br = true) (hlabels : br.labels = labels Q)
    (hc : 12 * primeCost e br.rows ≤ 1120 * (e * br.scale))
    (h0Q : (0 : ZMod e) ∉ Q) {μ : ZMod e → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    (hrows : PrimeRows e b C Q μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ 1 / 12 := by
  classical
  simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hbr
  obtain ⟨⟨⟨hscale, hrowsOK⟩, hloads⟩, -⟩ := hbr
  rw [hlabels] at hrowsOK hloads
  -- The objective is the total mass of the variables `0 :: Π`.
  have hobj : μ 0 + ∑ r ∈ Q, μ r = ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod e) := by
    have h0 : (0 : ℕ) ∉ (labels Q).toFinset := fun h =>
      h0Q (by simpa using natCast_mem_of_mem_labels (List.mem_toFinset.mp h))
    rw [List.toFinset_cons, Finset.sum_insert h0, toFinset_labels,
      Finset.sum_image fun x _ y _ h => ZMod.val_injective e h, Nat.cast_zero]
    simp only [ZMod.natCast_zmod_val]
  have hscale' : (0 : ℝ) < br.scale := by exact_mod_cast hscale
  have hdual : ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod e) ≤ (br.rows.map fun r =>
      ((r.weight : ℝ) / br.scale) * ((primeRhs e r.family r.word.length : ℝ) / 1120)).sum :=
    sum_le_of_dual_finset br.rows (0 :: labels Q).toFinset (fun r => (r.weight : ℝ) / br.scale)
      (fun r t => (Kernel.coeff r t : ℝ))
      (fun r => (primeRhs e r.family r.word.length : ℝ) / 1120)
      (fun t => μ (t : ZMod e)) (fun t _ => hμ _) (fun r _ => by positivity)
      (fun r hr => primeRow_sound hb hrows (hrowsOK r hr)) fun t ht => by
        rw [primeLoad_div, le_div_iff₀ hscale', one_mul]
        exact_mod_cast hloads t (List.mem_toFinset.mp ht)
  rw [primeCost_div] at hdual
  have hcost' : 12 * (primeCost e br.rows : ℝ) ≤ 1120 * (e * br.scale) := by
    exact_mod_cast hc
  have he : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_neZero e
  rw [hobj, div_le_iff₀ he]
  refine hdual.trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hcost']

private theorem primeBound_of_blocks {bn : ℕ} {b : ZMod e} (hb : (bn : ZMod e) = b) {blocks : List Block}
    (hcores : blocks.map Block.core = Kernel.cores e bn)
    (hok : blocks.all (blockOK e bn) = true)
    (hcost : blocks.all (primeBlockCostOK e) = true) {C Q : Finset (ZMod e)} {μ : ZMod e → ℝ}
    (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => b - c)) (hQ : Disjoint Q (C.image fun c => b - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hrows : PrimeRows e b C Q μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ 1 / 12 := by
  subst hb
  have hcore : labels C ∈ blocks.map Block.core := hcores ▸ labels_mem_cores h0 hcard hC
  obtain ⟨blk, hblk, hcore⟩ := List.mem_map.mp hcore
  have hblk' := List.all_eq_true.mp hok blk hblk
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hblk'
  obtain ⟨hlist, hbranches⟩ := hblk'
  rw [hcore] at hlist hbranches
  have hmem : labels Q ∈ blk.branches.map Branch.labels := hlist ▸ labels_mem_allowed hQ h0Q
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hcost blk hblk) br hbr
  exact primeBranch_sound rfl (hbranches br hbr) hlabels (Nat.ble_eq.mp hc) h0Q hμ hrows

private theorem primeBlock11_00_cost : primeBlockCostOK 11 block11_00 = true := by
  decide +kernel

private theorem primeBlock11_01_cost : primeBlockCostOK 11 block11_01 = true := by
  decide +kernel

private theorem primeBlock11_02_cost : primeBlockCostOK 11 block11_02 = true := by
  decide +kernel

private theorem primeBlock11_03_cost : primeBlockCostOK 11 block11_03 = true := by
  decide +kernel

private theorem primeBlock11_04_cost : primeBlockCostOK 11 block11_04 = true := by
  decide +kernel

private theorem primeBlock11_05_cost : primeBlockCostOK 11 block11_05 = true := by
  decide +kernel

private theorem primeBlock11_06_cost : primeBlockCostOK 11 block11_06 = true := by
  decide +kernel

private theorem primeBlock11_07_cost : primeBlockCostOK 11 block11_07 = true := by
  decide +kernel

private theorem primeBlock11_08_cost : primeBlockCostOK 11 block11_08 = true := by
  decide +kernel

private theorem primeBlock11_09_cost : primeBlockCostOK 11 block11_09 = true := by
  decide +kernel

private theorem primeBlock11_10_cost : primeBlockCostOK 11 block11_10 = true := by
  decide +kernel

private theorem primeBlock11_11_cost : primeBlockCostOK 11 block11_11 = true := by
  decide +kernel

private theorem primeBlock11_12_cost : primeBlockCostOK 11 block11_12 = true := by
  decide +kernel

private theorem primeBlock11_13_cost : primeBlockCostOK 11 block11_13 = true := by
  decide +kernel

private theorem primeBlock11_14_cost : primeBlockCostOK 11 block11_14 = true := by
  decide +kernel

private theorem primeBlock11_15_cost : primeBlockCostOK 11 block11_15 = true := by
  decide +kernel

private theorem primeBlocks11_cost : blocks11.all (primeBlockCostOK 11) = true := by
  simp only [blocks11, List.all_cons, List.all_nil,
    primeBlock11_00_cost, primeBlock11_01_cost, primeBlock11_02_cost,
    primeBlock11_03_cost, primeBlock11_04_cost, primeBlock11_05_cost,
    primeBlock11_06_cost, primeBlock11_07_cost, primeBlock11_08_cost,
    primeBlock11_09_cost, primeBlock11_10_cost, primeBlock11_11_cost,
    primeBlock11_12_cost, primeBlock11_13_cost, primeBlock11_14_cost,
    primeBlock11_15_cost,
    Bool.and_true]

private theorem primeBlock13_00_cost : primeBlockCostOK 13 block13_00 = true := by
  decide +kernel

private theorem primeBlock13_01_cost : primeBlockCostOK 13 block13_01 = true := by
  decide +kernel

private theorem primeBlock13_02_cost : primeBlockCostOK 13 block13_02 = true := by
  decide +kernel

private theorem primeBlock13_03_cost : primeBlockCostOK 13 block13_03 = true := by
  decide +kernel

private theorem primeBlock13_04_cost : primeBlockCostOK 13 block13_04 = true := by
  decide +kernel

private theorem primeBlock13_05_cost : primeBlockCostOK 13 block13_05 = true := by
  decide +kernel

private theorem primeBlock13_06_cost : primeBlockCostOK 13 block13_06 = true := by
  decide +kernel

private theorem primeBlock13_07_cost : primeBlockCostOK 13 block13_07 = true := by
  decide +kernel

private theorem primeBlock13_08_cost : primeBlockCostOK 13 block13_08 = true := by
  decide +kernel

private theorem primeBlock13_09_cost : primeBlockCostOK 13 block13_09 = true := by
  decide +kernel

private theorem primeBlock13_10_cost : primeBlockCostOK 13 block13_10 = true := by
  decide +kernel

private theorem primeBlock13_11_cost : primeBlockCostOK 13 block13_11 = true := by
  decide +kernel

private theorem primeBlock13_12_cost : primeBlockCostOK 13 block13_12 = true := by
  decide +kernel

private theorem primeBlock13_13_cost : primeBlockCostOK 13 block13_13 = true := by
  decide +kernel

private theorem primeBlock13_14_cost : primeBlockCostOK 13 block13_14 = true := by
  decide +kernel

private theorem primeBlock13_15_cost : primeBlockCostOK 13 block13_15 = true := by
  decide +kernel

private theorem primeBlock13_16_cost : primeBlockCostOK 13 block13_16 = true := by
  decide +kernel

private theorem primeBlock13_17_cost : primeBlockCostOK 13 block13_17 = true := by
  decide +kernel

private theorem primeBlock13_18_cost : primeBlockCostOK 13 block13_18 = true := by
  decide +kernel

private theorem primeBlock13_19_cost : primeBlockCostOK 13 block13_19 = true := by
  decide +kernel

private theorem primeBlock13_20_cost : primeBlockCostOK 13 block13_20 = true := by
  decide +kernel

private theorem primeBlock13_21_cost : primeBlockCostOK 13 block13_21 = true := by
  decide +kernel

private theorem primeBlock13_22_cost : primeBlockCostOK 13 block13_22 = true := by
  decide +kernel

private theorem primeBlock13_23_cost : primeBlockCostOK 13 block13_23 = true := by
  decide +kernel

private theorem primeBlock13_24_cost : primeBlockCostOK 13 block13_24 = true := by
  decide +kernel

private theorem primeBlock13_25_cost : primeBlockCostOK 13 block13_25 = true := by
  decide +kernel

private theorem primeBlock13_26_cost : primeBlockCostOK 13 block13_26 = true := by
  decide +kernel

private theorem primeBlock13_27_cost : primeBlockCostOK 13 block13_27 = true := by
  decide +kernel

private theorem primeBlock13_28_cost : primeBlockCostOK 13 block13_28 = true := by
  decide +kernel

private theorem primeBlock13_29_cost : primeBlockCostOK 13 block13_29 = true := by
  decide +kernel

private theorem primeBlock13_30_cost : primeBlockCostOK 13 block13_30 = true := by
  decide +kernel

private theorem primeBlock13_31_cost : primeBlockCostOK 13 block13_31 = true := by
  decide +kernel

private theorem primeBlocks13_cost : blocks13.all (primeBlockCostOK 13) = true := by
  simp only [blocks13, List.all_cons, List.all_nil,
    primeBlock13_00_cost, primeBlock13_01_cost, primeBlock13_02_cost,
    primeBlock13_03_cost, primeBlock13_04_cost, primeBlock13_05_cost,
    primeBlock13_06_cost, primeBlock13_07_cost, primeBlock13_08_cost,
    primeBlock13_09_cost, primeBlock13_10_cost, primeBlock13_11_cost,
    primeBlock13_12_cost, primeBlock13_13_cost, primeBlock13_14_cost,
    primeBlock13_15_cost, primeBlock13_16_cost, primeBlock13_17_cost,
    primeBlock13_18_cost, primeBlock13_19_cost, primeBlock13_20_cost,
    primeBlock13_21_cost, primeBlock13_22_cost, primeBlock13_23_cost,
    primeBlock13_24_cost, primeBlock13_25_cost, primeBlock13_26_cost,
    primeBlock13_27_cost, primeBlock13_28_cost, primeBlock13_29_cost,
    primeBlock13_30_cost, primeBlock13_31_cost,
    Bool.and_true]

/-- The real masses of a prime receiver at the right endpoint have mean at most 1/12. -/
theorem primeReceivers_bound (e : ℕ) (he : e = 11 ∨ e = 13) (C Q : Finset (ZMod e))
    (μ : ZMod e → ℝ) (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => ((e - 1 : ℕ) : ZMod e) - c))
    (hQ : Disjoint Q (C.image fun c => ((e - 1 : ℕ) : ZMod e) - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r)
    (hrows : PrimeRows e ((e - 1 : ℕ) : ZMod e) C Q μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ 1 / 12 := by
  rcases he with rfl | rfl
  · exact primeBound_of_blocks (bn := 10) (by decide) blocks11_cores blocks11_ok primeBlocks11_cost
      h0 hcard hC hQ h0Q hμ hrows
  · exact primeBound_of_blocks (bn := 12) (by decide) blocks13_cores blocks13_ok primeBlocks13_cost
      h0 hcard hC hQ h0Q hμ hrows

end Erdos361.Certificates.Row22Prime
