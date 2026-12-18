module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Checker for the exceptional pair orders of the row 25 top cap

At orders 8 and 9 the pair bound for the row 25 top cap has exceptions with ranks
`{0}` and `{0, j}`. There the target lies in the fourfold of the labels: at order 8 the target `4`
is a sum of four slots from `{0, j}`, and at order 9 each target `3` and `6` is a sum of three
slots from `{0, j, v}` and one from `{0, j}`, for every third label `v`. A `Witness` names the
four slot entries of one such sum, and `coverOK` checks that every case has a passing witness.
At order 8 the third label is `v = j`, so the long support is `{0, j}`. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row25PairExceptions

/-- One case `(j, v, target)` and the four slot entries that reach its target. -/
structure Witness where
  /-- The nonzero label `j` of the short support `{0, j}`. -/
  j : ℕ
  /-- The third label `v` of the long support `{0, j, v}`. -/
  v : ℕ
  /-- The target. -/
  target : ℕ
  /-- The entry of the first long slot. -/
  first : ℕ
  /-- The entry of the second long slot. -/
  second : ℕ
  /-- The entry of the third long slot. -/
  third : ℕ
  /-- The entry of the short slot. -/
  short : ℕ

/-- The cases of order 8: every nonzero label `j`, with `v = j` and target `4`. -/
def eightCases : List (ℕ × ℕ × ℕ) := (List.range' 1 7).map fun j => (j, j, 4)

/-- The cases of order 9: every pair of distinct nonzero labels `j` and `v`, with targets `3`
and `6`. -/
def nineCases : List (ℕ × ℕ × ℕ) :=
  (List.range' 1 8).flatMap fun j => ((List.range' 1 8).filter fun v => !Nat.beq v j).flatMap
    fun v => [(j, v, 3), (j, v, 6)]

/-- `x` is one of `0`, `j` and `v`, on `Nat.beq`. -/
def isLabel (x j v : ℕ) : Bool := Nat.beq x 0 || Nat.beq x j || Nat.beq x v

/-- The entries lie in their supports and sum to the target modulo `e`. -/
def witnessOK (e : ℕ) (w : Witness) : Bool :=
  isLabel w.first w.j w.v && isLabel w.second w.j w.v && isLabel w.third w.j w.v &&
    isLabel w.short w.j w.j &&
    Nat.beq (Nat.mod (Nat.add (Nat.add w.first w.second) (Nat.add w.third w.short)) e) w.target

/-- Every case has a passing witness among the data. -/
def coverOK (e : ℕ) (cases : List (ℕ × ℕ × ℕ)) (data : List Witness) : Bool :=
  cases.all fun c => data.any fun w =>
    Nat.beq w.j c.1 && Nat.beq w.v c.2.1 && Nat.beq w.target c.2.2 && witnessOK e w

/-- A checked entry lies in its support. -/
theorem mem_of_isLabel {e x j v : ℕ} (h : isLabel x j v = true) :
    (x : ZMod e) ∈ ({0, (j : ZMod e), (v : ZMod e)} : Finset (ZMod e)) := by
  simp only [isLabel, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with (rfl | rfl) | rfl <;> simp

/-- A passing witness puts its target in the word of three long slots and one short slot. -/
theorem witnessOK_sound {e : ℕ} {w : Witness} (h : witnessOK e w = true) :
    (w.target : ZMod e) ∈ (({0, (w.j : ZMod e), (w.v : ZMod e)} : Finset (ZMod e)) +
      {0, (w.j : ZMod e), (w.v : ZMod e)}) + ({0, (w.j : ZMod e), (w.v : ZMod e)} +
        {0, (w.j : ZMod e)}) := by
  simp only [witnessOK, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  have h₅ : (w.first + w.second + (w.third + w.short)) % e = w.target := h₅
  have hshort : (w.short : ZMod e) ∈ ({0, (w.j : ZMod e)} : Finset (ZMod e)) := by
    have h := mem_of_isLabel (e := e) h₄
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at h ⊢
    exact h
  rw [← h₅, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  exact Finset.add_mem_add (Finset.add_mem_add (mem_of_isLabel h₁) (mem_of_isLabel h₂))
    (Finset.add_mem_add (mem_of_isLabel h₃) hshort)

/-- **Soundness.** Every case of a passing cover reaches its target. -/
theorem coverOK_sound {e : ℕ} {cases : List (ℕ × ℕ × ℕ)} {data : List Witness}
    (h : coverOK e cases data = true) {j v t : ℕ} (hc : (j, v, t) ∈ cases) :
    (t : ZMod e) ∈ (({0, (j : ZMod e), (v : ZMod e)} : Finset (ZMod e)) +
      {0, (j : ZMod e), (v : ZMod e)}) + ({0, (j : ZMod e), (v : ZMod e)} +
        {0, (j : ZMod e)}) := by
  obtain ⟨w, -, hw⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ hc)
  simp only [Bool.and_eq_true, Nat.beq_eq] at hw
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hok⟩ := hw
  exact witnessOK_sound hok

end Erdos361.Certificates.Row25PairExceptions
