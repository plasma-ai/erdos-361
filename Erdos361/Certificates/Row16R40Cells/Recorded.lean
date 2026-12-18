module

public import Erdos361.Certificates.Row16R40Cells.Selection
public import Erdos361.Certificates.Row16R40Envelope.PrefixData
public import Erdos361.Certificates.Row16R40Triples.Data

/-! # Verified lookup of the shared R40 cutoff and retained-prefix records -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Cells

open Row16R40Envelope (prefixRecords)
open Row16R40Triples (blocks knots)

/-- Structural comparison of the two natural-number fields of a fraction. -/
def literalEq (p q : NQ) : Bool := Nat.beq p.num q.num && Nat.beq p.denPred q.denPred

/-- The block appears in the shared cutoff grid. -/
def blockRecordedQ (L U : NQ) : Bool :=
  (blocks knots).any fun b => literalEq b.1 L && literalEq b.2 U

/-- The prefix is zero or appears in the shared accepted-prefix table. -/
def prefixRecordedQ (U : NQ) (c : Cell) : Bool :=
  (Nat.beq c.p.num 0 && Nat.beq c.prefixCost.num 0) ||
    prefixRecords.any fun p => literalEq p.1 U && literalEq p.2.1 c.p && literalEq p.2.2 c.prefixCost

/-- A selection can use the shared triple and accepted-prefix completeness theorems. -/
structure Recorded {s a : ℝ} (sel : Selection s a) : Prop where
  /-- The cutoff block is in the checked triple table. -/
  block : (sel.lower, sel.upper) ∈ blocks knots
  /-- A zero prefix has zero cost. Every positive prefix has a record. -/
  acceptedPrefix : ((sel.cell.p.val : ℝ) = 0 ∧ (sel.cell.prefixCost.val : ℝ) = 0) ∨
    (sel.upper, sel.cell.p, sel.cell.prefixCost) ∈ prefixRecords

/-- A structural fraction match preserves the original recorded value. -/
theorem literalEq_sound {p q : NQ} (h : literalEq p q = true) : p = q := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have hnum := Nat.eq_of_beq_eq_true h₁
  have hden := Nat.eq_of_beq_eq_true h₂
  cases p
  cases q
  dsimp at hnum hden
  subst_vars
  rfl

/-- A checked cutoff pair is in the shared R40 grid. -/
theorem blockRecordedQ_sound {L U : NQ} (h : blockRecordedQ L U = true) : (L, U) ∈ blocks knots := by
  obtain ⟨⟨v, w⟩, hm, hb⟩ := List.any_eq_true.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hb
  have hv : v = L := literalEq_sound h₁
  have hw : w = U := literalEq_sound h₂
  simpa only [hv, hw] using hm

private theorem prefix_sound {U : NQ} {c : Cell} (h : prefixRecordedQ U c = true) :
    ((c.p.val : ℝ) = 0 ∧ (c.prefixCost.val : ℝ) = 0) ∨
      (U, c.p, c.prefixCost) ∈ prefixRecords := by
  rw [prefixRecordedQ, Bool.or_eq_true] at h
  rcases h with hz | hp
  · left
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hz
    simp [NQ.val, Nat.eq_of_beq_eq_true h₁, Nat.eq_of_beq_eq_true h₂]
  · right
    obtain ⟨⟨e, p, z⟩, hm, hq⟩ := List.any_eq_true.mp hp
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := by simpa only [Bool.and_eq_true] using hq
    have he : e = U := literalEq_sound h₁
    have hpc : p = c.p := literalEq_sound h₂
    have hzc : z = c.prefixCost := literalEq_sound h₃
    simpa only [he, hpc, hzc] using hm

/-- Coverage passes the checked record memberships on to the physical selection. -/
theorem select_of_recorded {L U : NQ} {cells : List Cell} {s a : ℝ}
    (hcheck : cells.all (Cell.check L U) = true)
    (hchain : checkChain (NQ.ofFrac 1 1000) (U.divNat 2) cells = true) (hne : cells ≠ [])
    (hL : (1 / 4 : ℝ) ≤ L.val) (hU : (U.val : ℝ) ≤ 8 / 29)
    (hlo : (L.val : ℝ) ≤ s) (hhi : s ≤ U.val) (ha : 1 / 1000 ≤ a) (has : a ≤ s / 2)
    (hb : blockRecordedQ L U = true) (hp : cells.all (prefixRecordedQ U) = true) :
    ∃ sel : Selection s a, Recorded sel :=
  select_of_checked_with hcheck hchain hne hL hU hlo hhi ha has fun c hc _ _ _ =>
    ⟨blockRecordedQ_sound hb, prefix_sound (List.all_eq_true.mp hp c hc)⟩

end Erdos361.Certificates.Row16R40Cells
