module

public import Erdos361.Certificates.Row1Middle.Cover

/-! # Strict arithmetic checks for the order-four plateau -/

@[expose] public section

namespace Erdos361.Row1.FirstPlateau

open Certificates Certificates.Row1Middle Certificates.MovingCells

/-- The selected rows stay below one twentieth by a uniform margin. -/
def benchValue : NQ := 4999999999 / 100000000000

def strictCell (c : ScaleCell) : Cell :=
  { c.cell with intercept := SQ.ofNQ benchValue }

def strictTuple (c : ScaleCell) (k i : ℕ) : T4Generator.HighTuple :=
  { highTuple c k i with bench := benchValue }

def strictFourth (lo : ℚ) (p q k i e : ℕ) : Bool :=
  if (e + 1 : ℚ) / 4 ≤ (p / q : ℚ) * e then true else
  let ell := fourthEll lo p q k i e
  let (u, v, w, x, y) := fourthBands lo ell e
  fourthBandOK lo ell e u && fourthBandOK lo ell e v && fourthBandOK lo ell e w &&
    fourthBandOK lo ell e x && fourthBandOK lo ell e y &&
    decide (ell ≤ 1 ∧ lo ≤ y.endpt ∧ y.endpt ≤ x.endpt ∧ x.endpt ≤ w.endpt ∧
      w.endpt ≤ v.endpt ∧ v.endpt ≤ (79 / 280 : ℚ) ∧
      u.cap * (79 / 280 - v.endpt) + v.cap * (v.endpt - w.endpt) +
        w.cap * (w.endpt - x.endpt) + x.cap * (x.endpt - y.endpt) +
        y.cap * (y.endpt - lo) < (e : ℚ) / 20)

def strictPure (h e j : ℕ) : Bool :=
  let bs := pureBands h e j
  decide (pureDeficit h e j ≤ 1 / 2) && pureBandsOK h e j (pureLower h) bs &&
    decide (pureScore (pureLower h) bs < (e : ℚ) / 20)

def strictBands (lo : NQ) (b : SatBands) : Bool :=
  NQ.lt (satScoreThirteen lo b) (13 / 20) && NQ.lt (satScoreLarge lo b) (1 / 20)

def strictRow (c : ScaleCell) (r : SelectedRow) : Bool :=
  match r.kind with
  | .sharpPower5 k i => sharpTupleOK 2 9 T4Generator.highCases5 (strictTuple c k i)
  | .highPower5 k i => T4Generator.highTupleOK 2 9 T4Generator.highCases5 (strictTuple c k i)
  | .highPower6 k i => T4Generator.highTupleOK 2 11 T4Generator.highCases6 (strictTuple c k i)
  | .strongerFourth p q k i => fourthOrders.all (strictFourth c.lo.val p q k i)
  | .saturatedDouble _ _ _ b | .saturatedFourth _ _ b => strictBands c.lo b
  | _ => true

def strictRows (c : ScaleCell) : Bool := c.rows.all (strictRow c)

end Erdos361.Row1.FirstPlateau
