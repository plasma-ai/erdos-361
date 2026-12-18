module

public import Erdos361.Certificates.T6TripledWidths.Secondary13
public import Erdos361.Certificates.T6TripledWidths.GlobalTables
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Ring

/-! # Width certificate checks for prime tripled quotients -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row20.TripledPrime

open Erdos361.Certificates.T6TripledWidths

/-- The geometric counting cutoff, as a rational for the certificate checks. -/
def scoreCutoff : ℚ := 921 / 3080

/-- The scale floor used in the ramp width certificate. -/
def scaleFloor : ℚ := 414127999 / 32541250000

/-- Interpret the stored residue list in the actual quotient. -/
def coreSet (p : ℕ) (support : List ℕ) : Finset (ZMod p) :=
  support.toFinset.image (Nat.cast : ℕ → ZMod p)

/-- The lowest power whose tail reaches this residue, or zero if unavailable. -/
def tailIndex {p : ℕ} (C : Finset (ZMod p)) (r : ZMod p) : ℕ :=
  if r ∈ C then 1 else if r ∈ C + C then 2 else if r ∈ C + C + C then 3 else 0

/-- One complementary word and the scale floor `F` both give a lower floor. -/
def floorAt {p : ℕ} (F : ℚ) (b : ℕ) (H : ℕ → ℚ) (C : Finset (ZMod p)) (r h : ℕ) : ℚ :=
  let k := tailIndex C ((b : ZMod p) - (h : ZMod p) * (r : ZMod p))
  if k = 0 then F else max F ((1 - H k) / h)

/-- The pure arity reaching the target at a nonzero residue, or zero if no pure word of
the residue reaches it. At a unit residue it is the target divided by the residue. -/
def pureArity (p b r : ℕ) : ℕ :=
  if Nat.gcd r p = 1 then ((b : ZMod p) * (r : ZMod p)⁻¹).val
  else ((List.range' 1 p).find? fun h => h * r % p == b % p).getD 0

/-- Progression packing and the pure symmetric comparison apply to a positive
occupied label with this floor. Without a pure arity only packing applies. -/
def capAt {p : ℕ} (F : ℚ) (b : ℕ) (H : ℕ → ℚ) (C : Finset (ZMod p)) (r h : ℕ) : ℚ :=
  let f := floorAt F b H C r h
  let mid : ℚ := 1 / (pureArity p b r : ℚ)
  min (scoreCutoff - f) (max (scoreCutoff - mid) (mid - f))

/-- Each cap follows from the zero-class bound, a support exclusion, or a
complementary word. -/
def capOK {p : ℕ} (F : ℚ) (b : ℕ) (H : ℕ → ℚ) (C : Finset (ZMod p)) (r : ℕ) (cap : ℚ) : Bool :=
  if r = 0 then decide (scoreCutoff - F ≤ cap)
  else if (b : ZMod p) - (r : ZMod p) ∈ C + C then true
  else (List.range' 1 p).any fun h => decide (capAt F b H C r h ≤ cap)

/-- The physical row bound before scaling by the stored denominator. -/
def rowBound {p : ℕ} (b : ℕ) (H : ℕ → ℚ) (C : Finset (ZMod p)) (row : WordRow) : ℚ :=
  (row.word.length : ℚ) * scoreCutoff - 1 +
    if row.receiver then 2 * H 1 else H (tailIndex C ((b : ZMod p) - (row.word.sum : ZMod p)))

/-- The repair uses a real complementary tail or a target word and fits
under the stored bound. -/
def rowOK (p : ℕ) (H : ℕ → ℚ) (c : Core) (row : WordRow) : Bool :=
  let C := coreSet p c.support
  let b := c.target
  (row.receiver || decide (0 < tailIndex C ((b : ZMod p) - (row.word.sum : ZMod p)))) &&
    decide (rowBound b H C row ≤ (row.bound c : ℚ) / c.denominator)

/-- A Boolean check over a list follows from the same check on consecutive chunks,
which lets large tables be checked by several smaller kernel reductions. -/
theorem all_of_chunks {α : Type*} (f : α → Bool) (n : ℕ) :
    ∀ (k : ℕ) (l : List α), l.length ≤ n * k → (∀ i < k, ((l.drop (n * i)).take n).all f = true) →
      l.all f = true
  | 0, l, hlen, _ => by
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    rw [hnil]
    rfl
  | k + 1, l, hlen, h => by
    rw [← List.take_append_drop n l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), all_of_chunks f n k (l.drop n) ?_ fun i hi => ?_⟩
    · rw [List.length_drop]
      rw [Nat.mul_succ] at hlen
      omega
    · have hi' := h (i + 1) (by omega)
      rwa [show n * (i + 1) = n + n * i by ring, ← List.drop_drop] at hi'

/-- A minimum-cap comparison on the same repaired core bounds every proper subsequence
of its eligible labels, and the table lists the full eligible support unless two of its
labels complete the target with a core residue. -/
def properCovered (proper : List (Core × ProperCover)) (b : Core × List Case) : Bool :=
  proper.any fun c => c.1.key == b.1.key && c.1.denominator == b.1.denominator &&
    c.1.caps == b.1.caps && c.2.labels == secondaryEligible b.1 &&
      (b.2.any (fun a => a.labels == c.2.labels) || !secondaryPairOK b.1 c.2.labels)

/-- The ordinary and repaired tables for this order use the given heights and scale
floor and cover all supports allowed by the normalized core. -/
structure WidthChecksOn (F : ℚ) (T : WidthTables) (p : ℕ) (H : ℕ → ℚ) : Prop where
  ordinary :
    (T.ordinary.filter fun c => c.key.order == p).all (fun c =>
      (List.range p).all fun r => capOK F c.key.target H (coreSet p c.key.support) r ((c.cap r : ℚ) / c.denominator)) = true
  repaired :
    (T.batches.filter fun b => b.1.order == p).all (fun b =>
      (List.range p).all fun r => capOK F b.1.target H (coreSet p b.1.support) r ((b.1.cap r : ℚ) / b.1.denominator)) = true
  rows :
    (T.batches.filter fun b => b.1.order == p).all (fun b => b.2.all fun a =>
      match a.witness with
      | .dual row _ => rowOK p H b.1 row
      | _ => true) = true
  secondary : (T.batches.filter fun b => b.1.order == p).all (fun b => secondaryCovered b || properCovered T.proper b) = true
  proper : (T.proper.filter fun b => b.1.order == p).all (fun c => T.batches.any fun b => b.1.key == c.1.key) = true

/-- The individual cap checks of one ordinary core at this order. -/
def ordinaryCapsOK (F : ℚ) (p : ℕ) (H : ℕ → ℚ) (c : OrdinaryCore) : Bool :=
  (List.range p).all fun r => capOK F c.key.target H (coreSet p c.key.support) r ((c.cap r : ℚ) / c.denominator)

/-- The `i`-th chunk of `n` consecutive ordinary cores of this order. -/
def ordinaryChunk (T : WidthTables) (p n i : ℕ) : List OrdinaryCore :=
  ((T.ordinary.filter fun c => c.key.order == p).drop (n * i)).take n

/-- The ordinary cap checks of an order follow from checks of its consecutive chunks, so that
no single kernel reduction holds a large table. -/
theorem ordinary_of_chunks {F : ℚ} {T : WidthTables} {p : ℕ} {H : ℕ → ℚ} (n k : ℕ)
    (hlen : (T.ordinary.filter fun c => c.key.order == p).length ≤ n * k)
    (h : ∀ i < k, (ordinaryChunk T p n i).all (ordinaryCapsOK F p H) = true) :
    (T.ordinary.filter fun c => c.key.order == p).all (fun c =>
      (List.range p).all fun r => capOK F c.key.target H (coreSet p c.key.support) r ((c.cap r : ℚ) / c.denominator)) =
        true :=
  all_of_chunks (ordinaryCapsOK F p H) n k _ hlen h

/-- The ramp tables use the ramp scale floor. -/
abbrev WidthChecks (p : ℕ) (H : ℕ → ℚ) : Prop := WidthChecksOn scaleFloor globalTables p H

/-- Each individual cap of a listed ordinary core of this order is checked. -/
theorem WidthChecksOn.ordinary_cap {F : ℚ} {T : WidthTables} {p : ℕ} {H : ℕ → ℚ} (checks : WidthChecksOn F T p H)
    {c : OrdinaryCore} (hc : c ∈ T.ordinary) (ho : c.key.order = p) {r : ℕ} (hr : r < p) :
    capOK F c.key.target H (coreSet p c.key.support) r ((c.cap r : ℚ) / c.denominator) = true := by
  have h := List.all_eq_true.mp checks.ordinary c (List.mem_filter.mpr ⟨hc, by simp [ho]⟩)
  exact List.all_eq_true.mp h r (List.mem_range.mpr hr)

/-- Each individual cap of a listed repaired core of this order is checked. -/
theorem WidthChecksOn.repaired_cap {F : ℚ} {T : WidthTables} {p : ℕ} {H : ℕ → ℚ} (checks : WidthChecksOn F T p H)
    {b : Core × List Case} (hb : b ∈ T.batches) (ho : b.1.order = p) {r : ℕ} (hr : r < p) :
    capOK F b.1.target H (coreSet p b.1.support) r ((b.1.cap r : ℚ) / b.1.denominator) = true := by
  have h := List.all_eq_true.mp checks.repaired b (List.mem_filter.mpr ⟨hb, by simp [ho]⟩)
  exact List.all_eq_true.mp h r (List.mem_range.mpr hr)

/-- Each word row of a listed repaired core of this order is checked. -/
theorem WidthChecksOn.repaired_row {F : ℚ} {T : WidthTables} {p : ℕ} {H : ℕ → ℚ} (checks : WidthChecksOn F T p H)
    {b : Core × List Case} (hb : b ∈ T.batches) (ho : b.1.order = p)
    {a : Case} (ha : a ∈ b.2) {row : WordRow} {d : ℕ} (h : a.witness = .dual row d) :
    rowOK p H b.1 row = true := by
  have hall := List.all_eq_true.mp checks.rows b (List.mem_filter.mpr ⟨hb, by simp [ho]⟩)
  have hr := List.all_eq_true.mp hall a ha
  simpa only [h] using hr

/-- Each minimum-cap core of this order is also a repaired core. -/
theorem WidthChecksOn.proper_batch {F : ℚ} {T : WidthTables} {p : ℕ} {H : ℕ → ℚ} (checks : WidthChecksOn F T p H)
    {c : Core × ProperCover} (hc : c ∈ T.proper) (ho : c.1.order = p) :
    ∃ b ∈ T.batches, b.1.key = c.1.key := by
  have h := List.all_eq_true.mp checks.proper c (List.mem_filter.mpr ⟨hc, by simp [ho]⟩)
  obtain ⟨b, hb, hk⟩ := List.any_eq_true.mp h
  exact ⟨b, hb, beq_iff_eq.mp hk⟩

/-- A support satisfying the label exclusions is a listed case or a proper
subsequence of the eligible labels of a minimum-cap core with the same caps. -/
theorem WidthChecksOn.secondary_lookup {F : ℚ} {T : WidthTables} {p : ℕ} {H : ℕ → ℚ}
    (checks : WidthChecksOn F T p H)
    {b : Core × List Case} (hb : b ∈ T.batches) (ho : b.1.order = p)
    {ls : List ℕ} (hsort : ls.Pairwise (· < ·)) (hrange : ∀ r ∈ ls, 0 < r ∧ r < b.1.order)
    (hsingle : ∀ r ∈ ls, ∀ x ∈ b.1.support, ∀ y ∈ b.1.support, (r + x + y) % b.1.order ≠ b.1.target)
    (hpair : ∀ x ∈ ls, ∀ y ∈ ls, ∀ z ∈ b.1.support, (x + y + z) % b.1.order ≠ b.1.target) :
    (∃ a ∈ b.2, a.labels = ls) ∨ ∃ c ∈ T.proper, c.1.order = b.1.order ∧
      c.1.denominator = b.1.denominator ∧ c.1.caps = b.1.caps ∧ ls.Sublist c.2.labels ∧
        ls.length < c.2.labels.length := by
  have hfilter : b ∈ T.batches.filter fun b => b.1.order == p :=
    List.mem_filter.mpr ⟨hb, by simp [ho]⟩
  have hcheck := List.all_eq_true.mp checks.secondary b hfilter
  have hmem := mem_secondarySupports hsort hrange hsingle hpair
  simp only [Bool.or_eq_true] at hcheck
  rcases hcheck with hcov | hcov
  · obtain ⟨a, ha, haq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov ls hmem)
    exact Or.inl ⟨a, ha, beq_iff_eq.mp haq⟩
  obtain ⟨c, hc, hdata⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, beq_iff_eq] at hdata
  obtain ⟨⟨⟨⟨hkey, hden⟩, hcaps⟩, hlabels⟩, hfull⟩ := hdata
  have hsub : ls.Sublist c.2.labels := by
    rw [hlabels]
    exact List.mem_sublists.mp (List.mem_filter.mp hmem).1
  by_cases hshort : ls.length < c.2.labels.length
  · exact Or.inr ⟨c, hc, congrArg CoreKey.order hkey, hden, hcaps, hsub, hshort⟩
  · have heq := hsub.eq_of_length_le (not_lt.mp hshort)
    rcases Bool.or_eq_true _ _ |>.mp hfull with hfull | hpair
    · obtain ⟨a, ha, haq⟩ := List.any_eq_true.mp hfull
      exact Or.inl ⟨a, ha, (beq_iff_eq.mp haq).trans heq.symm⟩
    · have hok := (List.mem_filter.mp hmem).2
      rw [heq] at hok
      simp [hok] at hpair

end Erdos361.Row20.TripledPrime
