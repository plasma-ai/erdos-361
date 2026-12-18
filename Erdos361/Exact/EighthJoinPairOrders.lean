module

public import Erdos361.Certificates.T7CapOrders.Rows
import Erdos361.Certificates.T7CapOrders.Blocks
import Erdos361.Certificates.T7CapOrders.Sound
import Erdos361.Certificates.Dual
import Mathlib.Tactic.Linarith

/-!
# Strict pair costs at the three small orders

The existing blocks supply all branches, valid rows and complete
coverage of their variables. Only the weighted costs need a tighter
comparison. In units of 1/120 the new bound is 249/25 per label.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.T7CapOrders

private def orderCost (e : ℕ) (blk : Block) : Bool :=
  blk.branches.all fun br =>
    Nat.ble (Nat.mul 25 (Kernel.cost e br.rows)) (Nat.mul 249 (Nat.mul e br.scale))

set_option maxHeartbeats 0 in
private theorem orders_nine : blocks9.all (orderCost 9) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem orders_eleven : blocks11.all (orderCost 11) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem orders_thirteen : blocks13.all (orderCost 13) = true := by
  decide +kernel

/-- Find the branch in the checked blocks and apply its weighted rows
with the stricter cost bound. -/
private theorem orders_bound {e : ℕ} [NeZero e] {bn : ℕ} {b : ZMod e}
    (hb : (bn : ZMod e) = b) {blocks : List Block}
    (hcores : blocks.map Block.core = Kernel.cores e bn)
    (hok : blocks.all (blockOK e bn) = true) (hstrict : blocks.all (orderCost e) = true)
    {C Q : Finset (ZMod e)} {μ : ZMod e → ℚ}
    (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => b - c)) (hQ : Disjoint Q (C.image fun c => b - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hrows : BranchRows e b C Q μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ 83 / 1000 := by
  classical
  subst hb
  have hcore : labels C ∈ blocks.map Block.core := hcores ▸ labels_mem_cores h0 hcard hC
  obtain ⟨blk, hblk, hcore⟩ := List.mem_map.mp hcore
  have hpass := List.all_eq_true.mp hok blk hblk
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hcore] at hpass
  have hmem : labels Q ∈ blk.branches.map Branch.labels := hpass.1 ▸ labels_mem_allowed hQ h0Q
  obtain ⟨br, hbr, hlabels⟩ := List.mem_map.mp hmem
  have hvalid := hpass.2 br hbr
  simp only [branchOK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Nat.ble_eq, hlabels]
    at hvalid
  obtain ⟨⟨⟨hscale, hrowsOK⟩, hloads⟩, -⟩ := hvalid
  have hcost := List.all_eq_true.mp hstrict blk hblk
  simp only [orderCost, List.all_eq_true, Nat.ble_eq, Nat.mul_eq] at hcost
  have hcost' : 25 * (Kernel.cost e br.rows : ℚ) ≤ 249 * (e * br.scale) := by
    exact_mod_cast hcost br hbr
  have hobj : μ 0 + ∑ r ∈ Q, μ r = ∑ t ∈ (0 :: labels Q).toFinset, μ (t : ZMod e) := by
    have hn : (0 : ℕ) ∉ (labels Q).toFinset := fun h =>
      h0Q (by simpa using natCast_mem_of_mem_labels (List.mem_toFinset.mp h))
    rw [List.toFinset_cons, Finset.sum_insert hn, toFinset_labels,
      Finset.sum_image fun x _ y _ h => ZMod.val_injective e h, Nat.cast_zero]
    simp only [ZMod.natCast_zmod_val]
  have hs : (0 : ℚ) < br.scale := by exact_mod_cast hscale
  have hdual := Certificates.sum_le_of_dual_finset br.rows (0 :: labels Q).toFinset
    (fun r => (r.weight : ℚ) / br.scale) (fun r t => (Kernel.coeff r t : ℚ))
    (fun r => (Kernel.rhs e r.family r.word.length : ℚ) / 120)
    (fun t => μ (t : ZMod e)) (fun t _ => hμ _) (fun r _ => by positivity)
    (fun r hr => row_sound rfl hrows (hrowsOK r hr)) fun t ht => by
      rw [Kernel.load_div, le_div_iff₀ hs, one_mul]
      exact_mod_cast hloads t (List.mem_toFinset.mp ht)
  rw [Kernel.cost_div, le_div_iff₀ (by positivity)] at hdual
  have he : (0 : ℚ) < e := by exact_mod_cast Nat.pos_of_neZero e
  rw [hobj, div_le_iff₀ he, ← mul_le_mul_iff_left₀ hs]
  linarith only [hcost', hdual]

/-- All three orders are bounded strictly below one twelfth. -/
theorem eighth_join_pair_orders (e : ℕ) (he : e ∈ ({9, 11, 13} : Finset ℕ))
    (C Q : Finset (ZMod e)) (μ : ZMod e → ℚ) (h0 : (0 : ZMod e) ∈ C)
    (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c))
    (hQ : Disjoint Q (C.image fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r)
    (hrows : BranchRows e (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) C Q μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ 83 / 1000 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact orders_bound (bn := 3) (by decide) blocks9_cores blocks9_ok orders_nine
      h0 hcard hC hQ h0Q hμ hrows
  · exact orders_bound (bn := 10) (by decide) blocks11_cores blocks11_ok orders_eleven
      h0 hcard hC hQ h0Q hμ hrows
  · exact orders_bound (bn := 12) (by decide) blocks13_cores blocks13_ok orders_thirteen
      h0 hcard hC hQ h0Q hμ hrows

end Erdos361.Reciprocal
