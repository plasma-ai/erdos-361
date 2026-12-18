module

public import Erdos361.Certificates.Kernel
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Defs

/-! # Rational strip checks for a saturated fourth at the middle cutoff -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def strongerFourthRank (e k : ℕ) : ℕ :=
  ((Finset.range (e + 1)).filter (fun d => 9 ≤ d ∧ d ∣ e)).sup
    (fun d => (e / d) * ((d + k - 1 - (((e - 1) / 2) * d + e - 1) / e) / k))

def fourthOrders : List ℕ := [11, 19, 23, 27, 31, 39, 43, 47]

def fourthEll (lo : ℚ) (p q k i e : ℕ) : ℚ :=
  1 - 2 * (79 / 280 - i * lo) + 2 * (1 - ((e + 1) / 4 - (p / q : ℚ) * e)) * (k * lo)

structure FourthBand where
  endpt : ℚ
  cap : ℕ
  copies : ℕ
  doubled : Bool

def fourthBandOK (lo ell : ℚ) (e : ℕ) (b : FourthBand) : Bool :=
  decide (b.endpt ≤ lo ∨ e ≤ b.cap ∨
    if b.doubled then
      (b.copies = 1 ∨ b.copies = 2) ∧ (b.copies : ℚ) * b.endpt + 1 < 2 * ell ∧
      3 - b.copies ≤ b.cap
    else
      0 < b.copies ∧ (b.copies : ℚ) * b.endpt < ell ∧ strongerFourthRank e b.copies ≤ b.cap)

def fourthBands (lo ell : ℚ) (e : ℕ) :
    FourthBand × FourthBand × FourthBand × FourthBand × FourthBand :=
  let top : ℚ := 79 / 280
  let eps : ℚ := 1 / 100000
  if e = 11 then
    let x := max lo (min top (ell / 6 - eps))
    let y := max x (min top (ell / 3 - eps))
    let z := max y (min top (ell / 2 - eps))
    (⟨top, 6, 1, false⟩, ⟨z, e, 0, false⟩,
      ⟨z, 3, 2, false⟩, ⟨y, 2, 3, false⟩, ⟨x, 1, 6, false⟩)
  else
    let x := max lo (ell - 1 / 2 - eps)
    let y := max x (min top (2 * ell - 1 - eps))
    let z := max y (min top (ell / 3 - eps))
    let w := max z (min top (ell / 2 - eps))
    (⟨top, strongerFourthRank e 1, 1, false⟩,
      ⟨w, if w = z then e else strongerFourthRank e 2, 2, false⟩,
      ⟨z, if z = y then e else strongerFourthRank e 3, 3, false⟩,
      ⟨y, if y = x then e else 2, 1, true⟩, ⟨x, 1, 2, true⟩)

def fourthOrderOK (lo : ℚ) (p q k i e : ℕ) : Bool :=
  if (e + 1 : ℚ) / 4 ≤ (p / q : ℚ) * e then true else
  let ell := fourthEll lo p q k i e
  let (u, v, w, x, y) := fourthBands lo ell e
  fourthBandOK lo ell e u && fourthBandOK lo ell e v && fourthBandOK lo ell e w &&
    fourthBandOK lo ell e x && fourthBandOK lo ell e y &&
    decide (ell ≤ 1 ∧ lo ≤ y.endpt ∧ y.endpt ≤ x.endpt ∧ x.endpt ≤ w.endpt ∧
      w.endpt ≤ v.endpt ∧ v.endpt ≤ (79 / 280 : ℚ) ∧
      u.cap * (79 / 280 - v.endpt) + v.cap * (v.endpt - w.endpt) +
        w.cap * (w.endpt - x.endpt) + x.cap * (x.endpt - y.endpt) +
        y.cap * (y.endpt - lo) ≤ (e : ℚ) / 20)

end Erdos361.Certificates.Row1Middle
