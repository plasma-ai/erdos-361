module

public import Erdos361.Certificates.SmallScale.Rows
public import Erdos361.Certificates.Row0SmallCells.Rows
import Erdos361.Certificates.SmallScale.Cells
import Erdos361.Certificates.SmallScale.Sound
import Erdos361.Certificates.Row0SmallCells.Cells
import Erdos361.Certificates.Row0SmallCells.Sound
import Erdos361.Certificates.Dual
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict dual costs for the small cells at seven thirtieths

The two cell families use different bin counts and row types.
In both families the checked dual weights cover each bin and
their scaled cost is strictly below one thirtieth.
-/

@[expose] public section

namespace Erdos361.Certificates.SmallScale

def StrictCell (l r : ℚ) : Prop :=
  ∀ m : ℕ → ℝ, (∀ i, 0 ≤ m i) → RowsHold l r m →
    ∑ i ∈ Finset.range (binCount l), m i < benchmark

set_option maxHeartbeats 2000000 in
private theorem strict_costs :
    cells.all (fun c => Nat.blt (30 * Kernel.cost c.rows) (c.scale * c.unit)) = true := by
  decide +kernel

open Kernel in
private theorem strict_cell {table : List CapEntry} (htable : table.all entryOK = true) {c : Cell}
    (h : checkCell table c = true) (hcost : 30 * Kernel.cost c.rows < c.scale * c.unit) :
    0 < c.left ∧ c.left < c.right ∧ binCount c.left = c.bins ∧
      ((c.bins - 1 : ℕ) : ℚ) * c.right ≤ anchor ∧ StrictCell c.left c.right := by
  simp only [checkCell, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Nat.sub_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo1, hlo2⟩, hhi2⟩, hscale⟩, hunit⟩, hlr⟩, hbins⟩, hfirst⟩, hlast⟩,
    hrows⟩, hloads⟩, -⟩ := h
  set l := NQ.ofFrac c.lo.1 c.lo.2
  set r := NQ.ofFrac c.hi.1 c.hi.2
  have hl : l.val = c.left := NQ.val_ofFrac _ hlo2
  have hr : r.val = c.right := NQ.val_ofFrac _ hhi2
  rw [← hl, ← hr]
  rw [NQ.lt_iff] at hlr
  rw [NQ.le_iff, NQ.val_nsmul, val_anchor] at hbins
  rw [NQ.lt_iff, NQ.val_nsmul, val_anchor] at hfirst
  rw [NQ.le_iff, NQ.val_nsmul, val_anchor] at hlast
  have hl0 : 0 < l.val := by
    rw [hl, Cell.left]
    exact div_pos (by exact_mod_cast hlo1) (by exact_mod_cast hlo2)
  have hbins0 : c.bins ≠ 0 := by
    rintro h0
    rw [h0, Nat.cast_zero, zero_mul] at hbins
    norm_num [anchor] at hbins
  have hcount : binCount l.val = c.bins := by
    rw [binCount, Nat.ceil_eq_iff hbins0, lt_div_iff₀ hl0, div_le_iff₀ hl0]
    exact ⟨hfirst, hbins⟩
  refine ⟨hl0, hlr, hcount, hlast, ?_⟩
  intro m hm hhold
  have hs : (c.scale : ℝ) ≠ 0 := by exact_mod_cast hscale.ne'
  have hu : (c.unit : ℝ) ≠ 0 := by exact_mod_cast hunit.ne'
  rw [hcount]
  calc ∑ i ∈ Finset.range c.bins, m i
      ≤ (c.rows.map fun p => (p.2.1 : ℝ) / c.scale * ((p.2.2 : ℝ) / c.unit)).sum := by
        refine sum_le_of_dual c.rows c.bins (fun p => (p.2.1 : ℝ) / c.scale)
          (fun p t => (p.1.coeff t : ℝ)) (fun p => (p.2.2 : ℝ) / c.unit) m hm
          (fun p _ => by positivity) (fun p hp => ?_) (fun t ht => ?_)
        · obtain ⟨⟨-, hadm⟩, hle⟩ := hrows p hp
          have hadm := admissible_sound hfirst.le hadm
          have hb := boundLE_sound htable hl0 hlr hlast hadm hle
          rw [NQ.val_ofFrac _ hunit] at hb
          rw [sum_coeff_mul m hadm]
          calc p.1.value m ≤ (p.1.bound l.val r.val : ℝ) := hhold p.1 (by rw [hcount]; exact hadm)
            _ ≤ ((p.2.2 / c.unit : ℚ) : ℝ) := by exact_mod_cast hb
            _ = (p.2.2 : ℝ) / c.unit := by push_cast; rfl
        · have hload := loadsOK_spec hloads t ht
          have hsum := load_mul hs t c.rows
          have hpos : (0 : ℝ) < c.scale := by exact_mod_cast hscale
          have hcast : (c.scale : ℝ) + Kernel.negLoad t c.rows ≤ Kernel.posLoad t c.rows := by
            exact_mod_cast hload
          have hmul : 1 * (c.scale : ℝ) ≤
              (c.rows.map fun p => (p.2.1 : ℝ) / c.scale * (p.1.coeff t : ℝ)).sum * c.scale := by
            rw [hsum]
            linarith
          exact le_of_mul_le_mul_right hmul hpos
    _ < benchmark := by
        have hsu : (0 : ℝ) < c.scale * c.unit := by positivity
        have hc := cost_mul hs hu c.rows
        have hcost' : (30 : ℝ) * Kernel.cost c.rows < c.scale * c.unit := by exact_mod_cast hcost
        refine lt_of_mul_lt_mul_right ?_ hsu.le
        rw [hc, benchmark]
        push_cast
        linarith

theorem smallScale_strict_cover {y : ℝ} (h1 : 1 / 500 ≤ y) (h2 : y ≤ 1 / 250) :
    ∃ l r : ℚ, 0 < l ∧ l < r ∧ (l : ℝ) ≤ y ∧ y ≤ r ∧
      ((binCount l - 1 : ℕ) : ℚ) * r ≤ anchor ∧ StrictCell l r := by
  obtain ⟨c, hc, hly, hyr⟩ :=
    chainOK_cover (h2.trans_eq (by norm_num)) cells_chain ((le_of_eq (by norm_num)).trans h1)
  obtain ⟨hl, hlr, hbins, hlast, hcell⟩ :=
    strict_cell capTable_ok (List.all_eq_true.mp cells_ok c hc)
      (Nat.blt_eq.mp (List.all_eq_true.mp strict_costs c hc))
  exact ⟨c.left, c.right, hl, hlr, hly, hyr, hbins ▸ hlast, hcell⟩

end Erdos361.Certificates.SmallScale


namespace Erdos361.Certificates.Row0SmallCells

def StrictCell (l r : ℚ) : Prop :=
  ∀ m : ℕ → ℝ, (∀ i, 0 ≤ m i) → RowsHold l r m →
    ∑ i ∈ Finset.range (binCount l), m i < SmallScale.benchmark

set_option maxHeartbeats 2000000 in
private theorem strict_costs :
    cells.all (fun c => Nat.blt (30 * Kernel.cost c.rows) (c.scale * c.unit)) = true := by
  decide +kernel

open SmallScale.Kernel (val_anchor)

private theorem strict_cell {table : List CapEntry} (htable : table.all entryOK = true) {c : Cell}
    (h : checkCell table c = true) (hcost : 30 * Kernel.cost c.rows < c.scale * c.unit) :
    0 < c.left ∧ c.left < c.right ∧ binCount c.left = c.bins ∧
      ((c.bins - 1 : ℕ) : ℚ) * c.right ≤ SmallScale.anchor ∧ StrictCell c.left c.right := by
  simp only [checkCell, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Nat.sub_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo1, hlo2⟩, hhi2⟩, hscale⟩, hunit⟩, hlr⟩, hbins⟩, hfirst⟩, hlast⟩,
    hrows⟩, hloads⟩, -⟩ := h
  set l := NQ.ofFrac c.lo.1 c.lo.2
  set r := NQ.ofFrac c.hi.1 c.hi.2
  have hl : l.val = c.left := NQ.val_ofFrac _ hlo2
  have hr : r.val = c.right := NQ.val_ofFrac _ hhi2
  rw [← hl, ← hr]
  rw [NQ.lt_iff] at hlr
  rw [NQ.le_iff, NQ.val_nsmul, val_anchor] at hbins
  rw [NQ.lt_iff, NQ.val_nsmul, val_anchor] at hfirst
  rw [NQ.le_iff, NQ.val_nsmul, val_anchor] at hlast
  have hl0 : 0 < l.val := by
    rw [hl, Cell.left]
    exact div_pos (by exact_mod_cast hlo1) (by exact_mod_cast hlo2)
  have hcount : binCount l.val = c.bins := by
    have hceil : ⌈SmallScale.anchor / l.val⌉₊ = c.bins + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), lt_div_iff₀ hl0, div_le_iff₀ hl0]
      push_cast at hbins ⊢
      exact ⟨by simpa using hfirst, hbins⟩
    rw [binCount, hceil, Nat.add_sub_cancel]
  refine ⟨hl0, hlr, hcount, hlast, ?_⟩
  intro m hm hhold
  have hs : (c.scale : ℝ) ≠ 0 := by exact_mod_cast hscale.ne'
  have hu : (c.unit : ℝ) ≠ 0 := by exact_mod_cast hunit.ne'
  rw [hcount]
  calc ∑ i ∈ Finset.range c.bins, m i
      ≤ (c.rows.map fun p => (p.2.1 : ℝ) / c.scale * ((p.2.2 : ℝ) / c.unit)).sum := by
        refine sum_le_of_dual c.rows c.bins (fun p => (p.2.1 : ℝ) / c.scale)
          (fun p t => (p.1.coeff t : ℝ)) (fun p => (p.2.2 : ℝ) / c.unit) m hm
          (fun p _ => by positivity) (fun p hp => ?_) (fun t ht => ?_)
        · obtain ⟨⟨-, hadm⟩, hle⟩ := hrows p hp
          have hadm := admissible_sound hfirst hadm
          have hb := boundLE_sound htable hl0 hlr hfirst hlast hadm hle
          rw [NQ.val_ofFrac _ hunit] at hb
          calc ∑ t ∈ Finset.range c.bins, (p.1.coeff t : ℝ) * m t
              ≤ p.1.value m := sum_coeff_le m hm hadm
            _ ≤ (p.1.bound l.val r.val : ℝ) := hhold p.1 (by rw [hcount]; exact hadm)
            _ ≤ ((p.2.2 / c.unit : ℚ) : ℝ) := by exact_mod_cast hb
            _ = (p.2.2 : ℝ) / c.unit := by push_cast; rfl
        · have hload := loadsOK_spec hloads t ht
          have hsum := load_mul hs t c.rows
          have hpos : (0 : ℝ) < c.scale := by exact_mod_cast hscale
          have hcast : (c.scale : ℝ) + Kernel.negLoad t c.rows ≤ Kernel.posLoad t c.rows := by
            exact_mod_cast hload
          have hmul : 1 * (c.scale : ℝ) ≤
              (c.rows.map fun p => (p.2.1 : ℝ) / c.scale * (p.1.coeff t : ℝ)).sum * c.scale := by
            rw [hsum]
            linarith
          exact le_of_mul_le_mul_right hmul hpos
    _ < SmallScale.benchmark := by
        have hsu : (0 : ℝ) < c.scale * c.unit := by positivity
        have hc := cost_mul hs hu c.rows
        have hcost' : (30 : ℝ) * Kernel.cost c.rows < c.scale * c.unit := by exact_mod_cast hcost
        refine lt_of_mul_lt_mul_right ?_ hsu.le
        rw [hc, SmallScale.benchmark]
        push_cast
        linarith

theorem smallCells_strict_cover {a : ℝ} (h1 : 1 / 250 ≤ a) (h2 : a ≤ 11 / 1000) :
    ∃ l r : ℚ, 0 < l ∧ (l : ℝ) ≤ a ∧ a ≤ r ∧
      ((binCount l - 1 : ℕ) : ℚ) * r ≤ SmallScale.anchor ∧ StrictCell l r := by
  obtain ⟨c, hc, hla, har⟩ :=
    chainOK_cover (h2.trans_eq (by norm_num)) cells_chain ((le_of_eq (by norm_num)).trans h1)
  obtain ⟨hl, -, hbins, hlast, hcell⟩ :=
    strict_cell capTable_ok (List.all_eq_true.mp cells_ok c hc)
      (Nat.blt_eq.mp (List.all_eq_true.mp strict_costs c hc))
  exact ⟨c.left, c.right, hl, hla, har, hbins ▸ hlast, hcell⟩

end Erdos361.Certificates.Row0SmallCells
