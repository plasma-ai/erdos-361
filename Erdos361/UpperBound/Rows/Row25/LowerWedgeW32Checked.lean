module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeConductorsGlobal
public import Erdos361.UpperBound.Rows.Row25.LowerWedgeW32Geometry

/-! # Indexed certificate checks for the lower-wedge words -/

@[expose] public section

namespace Erdos361.Row25

open Certificates.Row3Gap

/-- Check the word against the cell and the dual row that use it. -/
def lowerWedgeW32At (cells : List (LowerWedgeCell × List Row))
    (entry : (ℕ × ℕ) × LowerWedgeW32Recipe) : Bool :=
  match cells[entry.1.1]? with
  | none => false
  | some (L, rows) =>
      match rows[entry.1.2]? with
      | none => false
      | some r => (entry.2.geometryOK L && entry.2.rowOK L r) &&
          entry.2.ordersOK lowerWedgeGlobalFloor r.cap

/-- A successful lookup supplies the checks at the corresponding physical cell. -/
theorem lowerWedgeW32At_checked {cells : List (LowerWedgeCell × List Row)}
    {words : List ((ℕ × ℕ) × LowerWedgeW32Recipe)} {i j : ℕ} {L : LowerWedgeCell}
    {rows : List Row} {r : Row} {W : LowerWedgeW32Recipe}
    (hall : words.all (lowerWedgeW32At cells) = true) (hW : ((i, j), W) ∈ words)
    (hcell : cells[i]? = some (L, rows)) (hrow : rows[j]? = some r) :
    W.geometryOK L = true ∧ W.rowOK L r = true ∧ W.ordersOK lowerWedgeGlobalFloor r.cap = true := by
  have h := List.all_eq_true.mp hall _ hW
  simp only [lowerWedgeW32At, hcell, hrow, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end Erdos361.Row25
