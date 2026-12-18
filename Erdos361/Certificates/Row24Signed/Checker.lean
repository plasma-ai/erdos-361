module

public import Mathlib.Data.Rat.Cast.Order

/-! # Signed certificates for packing band O

Each constraint and row bound is affine in the least scale, cutoff, donor
mass and span. Nonnegative combinations of the constraints certify each
row's validity conditions and the final bound. The profile coefficients
of the weighted rows must add to one at the cutoff and cancel elsewhere,
except at cutoffs separately certified to be nonpositive.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

structure Form where
  ca : ℚ
  cs : ℚ
  cp : ℚ
  cw : ℚ
  c₀ : ℚ
  deriving DecidableEq

def Form.const (q : ℚ) : Form := ⟨0, 0, 0, 0, q⟩

def least : Form := ⟨1, 0, 0, 0, 0⟩

def cutoff : Form := ⟨0, 1, 0, 0, 0⟩

def mass : Form := ⟨0, 0, 1, 0, 0⟩

def span : Form := ⟨0, 0, 0, 1, 0⟩

def ramp : Form := ⟨0, 5 / 11, 0, 0, -1 / 11⟩

def Form.add (f g : Form) : Form :=
  ⟨f.ca + g.ca, f.cs + g.cs, f.cp + g.cp, f.cw + g.cw, f.c₀ + g.c₀⟩

def Form.sub (f g : Form) : Form :=
  ⟨f.ca - g.ca, f.cs - g.cs, f.cp - g.cp, f.cw - g.cw, f.c₀ - g.c₀⟩

def Form.smul (f : Form) (q : ℚ) : Form := ⟨q * f.ca, q * f.cs, q * f.cp, q * f.cw, q * f.c₀⟩

def Form.sum (fs : List Form) : Form := fs.foldr Form.add (Form.const 0)

def left (h : ℕ) : Form := (least.smul h).add ((span.sub mass).smul 2)

def right (h : ℕ) : Form :=
  ((least.smul h).add (span.smul ((h : ℚ) - 2))).add (mass.smul 2)

def leftThree (h : ℕ) : Form :=
  ((least.smul h).add (span.smul 6)).sub (mass.smul 12)

def rightThree (h : ℕ) : Form :=
  ((least.smul h).add (span.smul ((h : ℚ) - 6))).add (mass.smul 12)

structure Cell where
  sLo : ℚ
  sHi : ℚ
  aLoConst : ℚ
  aLoSlope : ℚ
  aHiConst : ℚ
  aHiSlope : ℚ
  threshold : ℕ

def Cell.base (c : Cell) : List Form :=
  [cutoff.sub (.const c.sLo), (Form.const c.sHi).sub cutoff,
    least.sub ((cutoff.smul c.aLoSlope).add (.const c.aLoConst)),
    ((cutoff.smul c.aHiSlope).add (.const c.aHiConst)).sub least,
    mass.sub (ramp.sub least), span.sub mass, (mass.smul 2).sub span,
    (cutoff.sub (least.smul 4)).sub span, (Form.const 1).sub mass, (Form.const 1).sub span]

def Cell.block (c : Cell) (h : ℕ) : Form :=
  if h ≤ c.threshold then (Form.const 1).sub (right h) else (left h).sub (.const 1)

def Cell.constraints (c : Cell) : List Form :=
  c.base ++ ((List.range 11).map (fun i => c.block (i + 2)) ++ [least, cutoff, mass, span])

def Cell.threeConstraints (c : Cell) (lo hi : Option ℚ) : List Form :=
  [cutoff.sub (.const c.sLo), (Form.const c.sHi).sub cutoff,
    least.sub ((cutoff.smul c.aLoSlope).add (.const c.aLoConst)),
    ((cutoff.smul c.aHiSlope).add (.const c.aHiConst)).sub least,
    mass.sub (ramp.sub least), span.sub (mass.smul 3), (mass.smul 4).sub span,
    (cutoff.sub (least.smul 4)).sub span, (Form.const 1).sub mass, (Form.const 1).sub span] ++
  (lo.toList.map fun q => span.sub (.const q)) ++ (hi.toList.map fun q => (Form.const q).sub span) ++
  ((List.range 7).map fun i => if i + 6 ≤ c.threshold then (Form.const 1).sub (rightThree (i + 6))
    else (leftThree (i + 6)).sub (.const 1)) ++ [least, cutoff, mass, span]

def leftParameterFour (h : ℕ) : Form :=
  ((least.smul h).add (span.smul 8)).sub (mass.smul 20)

def rightParameterFour (h : ℕ) : Form :=
  ((least.smul h).add (span.smul ((h : ℚ) - 8))).add (mass.smul 20)

def Cell.parameterFourConstraints (c : Cell) (pLo pHi wLo wHi : Option ℚ) : List Form :=
  [cutoff.sub (.const c.sLo), (Form.const c.sHi).sub cutoff,
    least.sub ((cutoff.smul c.aLoSlope).add (.const c.aLoConst)),
    ((cutoff.smul c.aHiSlope).add (.const c.aHiConst)).sub least,
    mass.sub (ramp.sub least), span.sub (mass.smul 4), (mass.smul 5).sub span,
    (cutoff.sub (least.smul 4)).sub span, (Form.const 1).sub mass, (Form.const 1).sub span] ++
  (pLo.toList.map fun q => mass.sub (.const q)) ++ (pHi.toList.map fun q => (Form.const q).sub mass) ++
  (wLo.toList.map fun q => span.sub (.const q)) ++ (wHi.toList.map fun q => (Form.const q).sub span) ++
  ((List.range 5).map fun i => if i + 8 ≤ c.threshold then (Form.const 1).sub (rightParameterFour (i + 8))
    else (leftParameterFour (i + 8)).sub (.const 1)) ++ [least, cutoff, mass, span]

abbrev Witness := List (ℕ × ℚ)

def residual (cs : List Form) (f : Form) (ws : Witness) : Form :=
  f.sub (Form.sum (ws.map fun v => (cs.getD v.1 (.const 0)).smul v.2))

def witnessOK (cs : List Form) (f : Form) (ws : Witness) : Bool :=
  let r := residual cs f ws
  ws.all (fun v => Nat.blt v.1 cs.length && decide (0 ≤ v.2)) &&
    decide (r.ca = 0 ∧ r.cs = 0 ∧ r.cp = 0 ∧ r.cw = 0 ∧ 0 ≤ r.c₀)

def allGatesOK (cs : List Form) : List Form → List Witness → Bool
  | [], [] => true
  | f :: fs, w :: ws => witnessOK cs f w && allGatesOK cs fs ws
  | _, _ => false

/-- The sorted donor-copy counts of the seven parameter-three words. -/
inductive ThreeWord where
  | singleTripleTriple
  | doubleDoubleTriple
  | singleSingleSingleDouble
  | doubleDoubleDouble
  | singleDoubleTriple
  | singleSingleDoubleDouble
  | singleSingleSingleTriple

def ThreeWord.copies : ThreeWord → List ℕ
  | .singleTripleTriple => [1, 3, 3]
  | .doubleDoubleTriple => [2, 2, 3]
  | .singleSingleSingleDouble => [1, 1, 1, 2]
  | .doubleDoubleDouble => [2, 2, 2]
  | .singleDoubleTriple => [1, 2, 3]
  | .singleSingleDoubleDouble => [1, 1, 2, 2]
  | .singleSingleSingleTriple => [1, 1, 1, 3]

/-- The six sorted parameter-four copy counts. -/
inductive FourWord where
  | singleTripleTriple
  | doubleDoubleTriple
  | singleDoubleDoubleDouble
  | singleSingleDoubleTriple
  | doubleTripleTriple
  | singleSingleTripleTriple

def FourWord.copies : FourWord → List ℕ
  | .singleTripleTriple => [1, 3, 3]
  | .doubleDoubleTriple => [2, 2, 3]
  | .singleDoubleDoubleDouble => [1, 2, 2, 2]
  | .singleSingleDoubleTriple => [1, 1, 2, 3]
  | .doubleTripleTriple => [2, 3, 3]
  | .singleSingleTripleTriple => [1, 1, 3, 3]

inductive GrowthShift where
  | none
  | least
  | greatest

def growthEnds (h : ℕ) (shift : GrowthShift) : Form × Form :=
  let bottom := least.smul h
  let top := (least.add span).smul h
  match shift with
  | .none => (bottom, top)
  | .least => (bottom.add least, top.add least)
  | .greatest => (bottom.add (least.add span), top.add (least.add span))

inductive Row where
  | mono (u v : Form)
  | site (u v : Form)
  | empty (u v : Form) (h j : ℕ)
  | filled (u v : Form) (h : ℕ)
  | zeroUpper (t : Form)
  | zeroLower (t : Form)
  | donorUpper (t : Form)
  | donorLower (t : Form)
  | donorSlope (t : Form)
  | pair (u v : Form)
  | dense (ts : List Form) (i j k : ℕ)
  | emptyThree (u v : Form) (h j : ℕ)
  | purity (u v w : Form)
  | copies (shape : ThreeWord) (slots : List (ℕ × Form)) (margin : ℚ)
  | windowMono (u v : Form)
  | growth (h : ℕ) (shift : GrowthShift)
  | fourCopies (shape : FourWord) (slots : List (ℕ × Form)) (margin : ℚ)

def Row.shapeOK : Row → Bool
  | .empty _ _ h j => Nat.ble 2 h && Nat.blt 0 j
  | .filled _ _ h => Nat.ble 2 h
  | .dense ts i j k =>
    decide (i < ts.length ∧ j < ts.length ∧ k < ts.length ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k)
  | .emptyThree .. | .purity .. | .copies .. | .windowMono .. | .growth .. | .fourCopies .. => false
  | _ => true

def Row.shapeThreeOK : Row → Bool
  | .emptyThree _ _ h j => Nat.ble 6 h && Nat.blt 0 j
  | .copies shape slots margin => decide (slots.map Prod.fst = shape.copies ∧ 0 < margin)
  | .empty .. | .filled .. | .dense .. | .donorSlope .. | .pair .. => false
  | .windowMono .. | .growth .. | .fourCopies .. => false
  | _ => true

def Row.shapeParameterFourOK : Row → Bool
  | .fourCopies shape slots margin => decide (slots.map Prod.fst = shape.copies ∧ 0 < margin)
  | .growth h .none => decide (2 ≤ h ∧ h ≤ 3)
  | .growth h .least | .growth h .greatest => decide (1 ≤ h ∧ h ≤ 2)
  | .empty .. | .emptyThree .. | .filled .. | .dense .. | .copies .. | .pair .. => false
  | _ => true

def Row.gates : Row → List Form
  | .mono u v | .site u v | .windowMono u v => [v.sub u]
  | .empty u v h j => [v.sub u, u.sub (((Form.const 1).sub (right h)).smul (1 / (j : ℚ))),
      (((Form.const 1).sub (left h)).smul (1 / (j : ℚ))).sub v]
  | .emptyThree u v h j => [v.sub u, u.sub (((Form.const 1).sub (rightThree h)).smul (1 / (j : ℚ))),
      (((Form.const 1).sub (leftThree h)).smul (1 / (j : ℚ))).sub v]
  | .filled u v h => [v.sub u, u.sub (left h), (right h).sub v]
  | .zeroUpper t => [least.sub t]
  | .zeroLower _ => []
  | .donorUpper t => [(cutoff.sub (least.smul 3)).sub t]
  | .donorLower t => [t.sub (least.add span)]
  | .donorSlope t => [t.sub least, (least.add span).sub t]
  | .pair u v => [u, v, (least.add (.const 1)).sub (u.add v)]
  | .dense ts i j k =>
    ts ++ [(least.add (.const 1)).sub (Form.sum ts)] ++
      [i, j, k].map (fun l => (ts.getD l (.const 0)).sub (least.add span))

  | .purity u v w => [u, v, w, ((least.add (.const 1)).sub span).sub ((u.add v).add w)]
  | .growth .. => []
  | .copies _ slots margin =>
    let ts := slots.map Prod.snd
    ts ++ [(least.add (.const 1)).sub (Form.sum ts)] ++
      slots.map (fun (h, t) => (t.sub ((least.add span).smul h)).sub (.const margin))

  | .fourCopies _ slots margin =>
    let ts := slots.map Prod.snd
    ts ++ [(least.add (.const 1)).sub (Form.sum ts),
      ((Form.const 1).sub (least.smul 9)).sub (.const margin),
      (((least.smul 9).add (mass.smul 45)).sub (.const 1)).sub (.const margin)] ++
      slots.map (fun (h, t) => (t.sub ((least.add span).smul h)).sub (.const margin))

abbrev Term := Form × ℚ

def windowTerms (t : Form) : List Term := [(t, 1), (t.sub least, -1)]

def Row.terms : Row → List Term
  | .mono u v | .filled u v _ => [(u, 1), (v, -1)]
  | .site u v | .empty u v _ _ | .emptyThree u v _ _ => [(v, 1), (u, -1)]
  | .zeroUpper t | .donorUpper t => [(t, 1)]
  | .zeroLower t | .donorLower t | .donorSlope t => [(t, -1)]
  | .pair u v => windowTerms u ++ windowTerms v
  | .dense ts _ _ _ => ts.flatMap windowTerms
  | .purity u v w => windowTerms u ++ windowTerms v ++ windowTerms w
  | .copies _ slots _ | .fourCopies _ slots _ => (slots.map Prod.snd).flatMap windowTerms
  | .windowMono u v => windowTerms u ++ (windowTerms v).map (fun t => (t.1, -t.2))
  | .growth h shift => [((growthEnds h shift).1, 1), ((growthEnds h shift).2, -1)]

def Row.cost : Row → Form
  | .site u v => v.sub u
  | .filled u v _ => u.sub v
  | .donorUpper _ => mass
  | .donorLower _ => mass.smul (-1)
  | .donorSlope t => ((least.add span).sub mass).sub t
  | .pair .. | .dense .. | .purity .. | .copies .. | .fourCopies .. => least
  | .growth h _ => mass.smul (-((h * (h + 1) / 2 : ℕ) : ℚ))
  | _ => .const 0

structure WeightedRow where
  row : Row
  weight : ℚ
  gates : List Witness

def WeightedRow.ok (cs : List Form) (shapeOK : Row → Bool) (wr : WeightedRow) : Bool :=
  decide (0 ≤ wr.weight) && shapeOK wr.row && allGatesOK cs wr.row.gates wr.gates

structure Certificate where
  rows : List WeightedRow
  zeroes : List (Form × Witness)
  bound : Witness

def Certificate.terms (d : Certificate) : List Term :=
  d.rows.flatMap fun wr => wr.row.terms.map fun t => (t.1, wr.weight * t.2)

def coefficient {α : Type} [DecidableEq α] (terms : List (α × ℚ)) (f : α) : ℚ :=
  (terms.map fun t => if t.1 = f then t.2 else 0).sum

def Certificate.coeff (d : Certificate) (f : Form) : ℚ := coefficient d.terms f

def Certificate.cost (d : Certificate) : Form :=
  Form.sum (d.rows.map fun wr => wr.row.cost.smul wr.weight)

def Certificate.cancelOK (d : Certificate) : Bool :=
  decide (d.coeff cutoff = 1) &&
    d.terms.all (fun t => decide (t.1 = cutoff ∨ d.coeff t.1 = 0) ||
      d.zeroes.any (fun z => decide (z.1 = t.1)))

def Certificate.okWith (cs : List Form) (shapeOK : Row → Bool) (d : Certificate) : Bool :=
  d.rows.all (WeightedRow.ok cs shapeOK) && d.cancelOK &&
    d.zeroes.all (fun z => witnessOK cs ((Form.const 0).sub z.1) z.2) &&
    witnessOK cs (ramp.sub d.cost) d.bound

def Certificate.ok (c : Cell) (d : Certificate) : Bool := d.okWith c.constraints Row.shapeOK

def Cell.emptyOK (c : Cell) (ws : Witness) : Bool := witnessOK c.constraints (.const (-1)) ws

def Cell.withThreshold (c : Cell) (threshold : ℕ) : Cell := { c with threshold := threshold }

inductive Evidence where
  | empty (witness : Witness)
  | rows (certificate : Certificate)

def Evidence.ok (c : Cell) : Evidence → Bool
  | .empty ws => c.emptyOK ws
  | .rows cert => cert.ok c

structure CheckedStrip where
  cell : Cell
  caseAt : ℕ → Evidence
  checked : ∀ h : ℕ, 1 ≤ h → h ≤ 12 → (caseAt h).ok (cell.withThreshold h) = true

structure WidthSlice where
  lower : Option ℚ
  upper : Option ℚ
  evidence : Evidence

def WidthSlice.ok (c : Cell) (slice : WidthSlice) : Bool :=
  let constraints := c.threeConstraints slice.lower slice.upper
  match slice.evidence with
  | .empty ws => witnessOK constraints (.const (-1)) ws
  | .rows cert => cert.okWith constraints Row.shapeThreeOK

/-- Check the joins of a chain of width slices, including both unbounded ends. -/
def widthChainOK (c : Cell) (lower : Option ℚ) : List WidthSlice → Bool
  | [] => false
  | slice :: rest =>
    decide (slice.lower = lower) && slice.ok c &&
      match slice.upper with
      | none => rest.isEmpty
      | some q => widthChainOK c (some q) rest

structure CheckedThreeStrip where
  cell : Cell
  slicesAt : ℕ → List WidthSlice
  checked : ∀ h : ℕ, 5 ≤ h → h ≤ 12 → widthChainOK (cell.withThreshold h) none (slicesAt h) = true

structure ParameterBox where
  pLo : Option ℚ
  pHi : Option ℚ
  wLo : Option ℚ
  wHi : Option ℚ

def ParameterBox.constraints (box : ParameterBox) (c : Cell) : List Form :=
  c.parameterFourConstraints box.pLo box.pHi box.wLo box.wHi

def ParameterBox.unbounded : ParameterBox := ⟨none, none, none, none⟩

inductive ParameterBoxTree where
  | leaf (evidence : Evidence)
  | massCut (value : ℚ) (lower upper : ParameterBoxTree)
  | spanCut (value : ℚ) (lower upper : ParameterBoxTree)

def Evidence.okParameterFour (c : Cell) (box : ParameterBox) : Evidence → Bool
  | .empty ws => witnessOK (box.constraints c) (.const (-1)) ws
  | .rows d => d.okWith (box.constraints c) Row.shapeParameterFourOK

def ParameterBoxTree.ok (c : Cell) : ParameterBoxTree → ParameterBox → Bool
  | .leaf e, box => e.okParameterFour c box
  | .massCut value lower upper, box =>
    lower.ok c { box with pHi := some value } && upper.ok c { box with pLo := some value }
  | .spanCut value lower upper, box =>
    lower.ok c { box with wHi := some value } && upper.ok c { box with wLo := some value }

structure CheckedParameterFourStrip where
  cell : Cell
  casesAt : ℕ → ParameterBoxTree
  checked : ∀ h : ℕ, 7 ≤ h → h ≤ 12 →
    (casesAt h).ok (cell.withThreshold h) ParameterBox.unbounded = true

end Erdos361.Certificates.Row24Signed
