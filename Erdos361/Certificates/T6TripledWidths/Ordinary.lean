module

public import Erdos361.Certificates.T6TripledWidths.Checker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Direct individual-width proofs for the ordinary cores -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The data identifying one core in the normalized enumeration. -/
structure CoreKey where
  /-- The order of the quotient. -/
  order : ℕ
  /-- The omitted target in the quotient. -/
  target : ℕ
  /-- The increasing list of core residues, including zero. -/
  support : List ℕ
deriving DecidableEq

/-- Forget the width data of a core with a secondary repair. -/
def Core.key (c : Core) : CoreKey := ⟨c.order, c.target, c.support⟩

/-- The common denominator and nonnegative individual cap numerators of an ordinary core. -/
structure OrdinaryCore where
  /-- The order, target and support. -/
  key : CoreKey
  /-- The common denominator of the caps. -/
  denominator : ℕ
  /-- The cap numerator at every residue, with zero for ineligible residues. -/
  caps : List ℕ

/-- The scaled cap at a residue. -/
def OrdinaryCore.cap (c : OrdinaryCore) (r : ℕ) : ℕ := c.caps[r]?.getD 0

/-- Check that the sum of the individual caps is below the benchmark. -/
def ordinaryOK (c : OrdinaryCore) : Bool :=
  Nat.blt 0 c.key.order && Nat.blt 0 c.denominator && Nat.beq c.caps.length c.key.order &&
    Nat.blt (56 * ((List.range c.key.order).map c.cap).sum) (3 * c.key.order * c.denominator)

/-- A checked ordinary core bounds all scaled physical widths satisfying its individual caps. -/
theorem ordinary_sound {c : OrdinaryCore} (h : ordinaryOK c = true) {m : ℕ → ℝ}
    (hm : ∀ r < c.key.order, m r ≤ (c.cap r : ℝ)) :
    (∑ r ∈ Finset.range c.key.order, m r) / c.denominator / c.key.order < 3 / 56 := by
  simp only [ordinaryOK, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨ho, hd⟩, _⟩, hnum⟩ := h
  have ho' : (0 : ℝ) < c.key.order := by exact_mod_cast ho
  have hd' : (0 : ℝ) < c.denominator := by exact_mod_cast hd
  have hbound : 56 * (((List.range c.key.order).map c.cap).sum : ℝ) <
      3 * (c.key.order : ℝ) * c.denominator := by exact_mod_cast hnum
  simp only [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum] at hbound
  have hsum := Finset.sum_le_sum (s := Finset.range c.key.order) fun r hr => hm r (Finset.mem_range.mp hr)
  rw [div_lt_iff₀ ho', div_lt_iff₀ hd']
  linarith

end Erdos361.Certificates.T6TripledWidths
