module

public import Mathlib.Data.Rat.Cast.Order

/-! # A rational cover for the last unit-step growth bracket -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left.GrowthHoles

structure Box where
  sLo : ℚ
  sHi : ℚ
  aLo : ℚ
  aHi : ℚ

def region : Box := ⟨133 / 440, 7 / 23, 119 / 2000, 596 / 9867⟩

def benchmark (s : ℚ) : ℚ := (4 * s - 1 / 2) / 13

def Box.base (B : Box) : ℚ := benchmark B.sLo + B.aLo / 8

def Box.deficit (B : Box) : ℚ :=
  min (B.sHi - 4 * B.aLo - B.base) ((1 - 16 * B.base) / 14)

def Box.splitCutoff (B : Box) (lower : Bool) : Box :=
  let middle := (B.sLo + B.sHi) / 2
  if lower then { B with sHi := middle } else { B with sLo := middle }

def Box.splitScale (B : Box) (lower : Bool) : Box :=
  let middle := (B.aLo + B.aHi) / 2
  if lower then { B with aHi := middle } else { B with aLo := middle }

structure Hole where
  lo : ℚ
  hi : ℚ
  arity : ℕ
  copies : ℕ
  shift : ℕ

def Hole.length (H : Hole) : ℚ := H.hi - H.lo

def Box.reflectionLo (B : Box) (H : Hole) : ℚ :=
  (1 - H.arity * B.base) / H.copies

def Box.reflectionHi (B : Box) (H : Hole) : ℚ :=
  (1 - (H.arity * B.aHi + 2 * B.deficit)) / H.copies

def Box.shiftLo (B : Box) (q : ℚ) : ℚ := B.sLo + min (q * B.aLo) (q * B.aHi)

def Box.shiftHi (B : Box) (q : ℚ) : ℚ := B.sHi + max (q * B.aLo) (q * B.aHi)

def Hole.ok (B : Box) (slot : Option ℕ) (H : Hole) : Bool :=
  let low := slot.elim 0 fun i => B.shiftLo ((H.shift : ℚ) - i - 1)
  let high := slot.elim 0 fun i => B.shiftHi ((H.shift : ℚ) - i - 1)
  decide (2 ≤ H.arity ∧ 0 < H.copies ∧ H.lo ≤ H.hi ∧
    B.reflectionLo H < low + H.lo ∧ high + H.hi < B.reflectionHi H)

def chain (B : Box) (slot : Option ℕ) (right : ℚ) (left : ℚ) : List Hole → Bool
  | [] => decide (left ≤ right)
  | H :: rest => decide (left ≤ H.lo) && H.ok B slot && chain B slot right H.hi rest

def remaining (left right : ℚ) (hs : List Hole) : ℚ :=
  right - left - (hs.map Hole.length).sum

def Box.windowStart (B : Box) (i : ℕ) : ℚ := max 0 ((i + 2) * B.aLo - B.sHi)

def windowCap (hi z₀ z₁ z₂ z₃ z₄ : ℚ) : ℚ :=
  let v := min z₁ (hi / 4)
  min (hi / 2) (z₀ + z₂) + min (v + z₃) (hi / 4 + v / 2) + z₄

inductive Node where
  | affine
  | direct (holes : List Hole)
  | windows (z₀ z₁ z₂ z₃ z₄ : List Hole)
  | splitCutoff (lower upper : Node)
  | splitScale (lower upper : Node)

/-- Check that the affine donor interval is empty, or check a disjoint list of holes and its score. -/
def check : Node → Box → Bool
  | .affine, B => decide (B.deficit < 0)
  | .direct hs, B => chain B none B.sHi B.aLo hs &&
      decide (0 ≤ B.aLo ∧ remaining B.aLo B.sHi hs ≤ benchmark B.sLo)
  | .windows z₀ z₁ z₂ z₃ z₄, B =>
      let start := B.windowStart
      let rem := fun i => remaining (start i) B.aHi
      chain B (some 0) B.aHi (start 0) z₀ && chain B (some 1) B.aHi (start 1) z₁ &&
      chain B (some 2) B.aHi (start 2) z₂ && chain B (some 3) B.aHi (start 3) z₃ &&
      chain B (some 4) B.aHi (start 4) z₄ &&
      decide (windowCap B.aHi (rem 0 z₀) (rem 1 z₁) (rem 2 z₂) (rem 3 z₃) (rem 4 z₄) ≤ benchmark B.sLo)
  | .splitCutoff lower upper, B => check lower (B.splitCutoff true) && check upper (B.splitCutoff false)
  | .splitScale lower upper, B => check lower (B.splitScale true) && check upper (B.splitScale false)

end Erdos361.Certificates.Row26Left.GrowthHoles
