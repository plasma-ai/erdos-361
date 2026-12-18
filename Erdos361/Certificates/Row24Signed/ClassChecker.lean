module

public import Erdos361.Certificates.Row24Signed.Checker

/-! # Signed class certificates for the step-four packing donor -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

abbrev ClassIndex := Fin 4
abbrev ClassPoint := ClassIndex × Form
abbrev ClassTerm := ClassPoint × ℚ

def leftFour (h : ℕ) : Form :=
  ((least.smul h).add (span.smul 2)).sub (mass.smul 8)

def rightFour (h : ℕ) : Form :=
  ((least.smul h).add (span.smul ((h : ℚ) - 2))).add (mass.smul 8)

def Cell.fourConstraints (c : Cell) (r : ClassIndex) : List Form :=
  [cutoff.sub (.const c.sLo), (Form.const c.sHi).sub cutoff,
    least.sub ((cutoff.smul c.aLoSlope).add (.const c.aLoConst)),
    ((cutoff.smul c.aHiSlope).add (.const c.aHiConst)).sub least,
    mass.sub (ramp.sub least), span.sub (mass.smul 4), (mass.smul 8).sub span,
    (cutoff.sub (least.smul 4)).sub span, (Form.const 1).sub mass, (Form.const 1).sub span] ++
  (((List.range 11).map (· + 2)).filter (fun h => decide (h * r.val % 4 = 0))).map
    (fun h => if h ≤ c.threshold then (Form.const 1).sub (rightFour h) else (leftFour h).sub (.const 1)) ++
  [least, cutoff, mass, span]

inductive ClassRow where
  | mono (c : ClassIndex) (u v : Form)
  | site (c : ClassIndex) (u v : Form)
  | zero (c : ClassIndex) (t : Form)
  | zeroDonor (c : ClassIndex) (t : Form)
  | donorUpper (t : Form)
  | donorLower (t : Form)
  | donorSlope (t : Form)
  | empty (c : ClassIndex) (u v : Form) (h j : ℕ)
  | filled (c : ClassIndex) (u v : Form) (h : ℕ)
  | purity (u v w : Form)
  | dense (ts : List Form) (i j : ℕ)

def ClassRow.shapeOK (r : ClassIndex) : ClassRow → Bool
  | .zeroDonor c _ => decide (c ≠ r)
  | .empty c _ _ h j => decide (2 ≤ h ∧ 0 < j ∧ (j * c.val + h * r.val) % 4 = 0)
  | .filled c _ _ h => decide (2 ≤ h ∧ h * r.val % 4 = c.val)
  | .dense ts i j => decide (i < ts.length ∧ j < ts.length ∧ i ≠ j)
  | _ => true

def ClassRow.gates : ClassRow → List Form
  | .mono _ u v | .site _ u v => [v.sub u]
  | .zero _ t => [least.sub t]
  | .zeroDonor _ t | .donorUpper t => [(cutoff.sub (least.smul 3)).sub t]
  | .donorLower t => [t.sub (least.add span)]
  | .donorSlope t => [(least.add span).sub t]
  | .empty _ u v h j => [v.sub u, u.sub (((Form.const 1).sub (rightFour h)).smul (1 / (j : ℚ))),
      (((Form.const 1).sub (leftFour h)).smul (1 / (j : ℚ))).sub v]
  | .filled _ u v h => [v.sub u, u.sub (leftFour h), (rightFour h).sub v]
  | .purity u v w => [u, v, w, ((least.add (.const 1)).sub span).sub ((u.add v).add w)]
  | .dense ts i j =>
    ts ++ [(least.add (.const 1)).sub (Form.sum ts)] ++
      [i, j].map (fun l => (ts.getD l (.const 0)).sub (least.add span))

def inClass (c : ClassIndex) (term : Term) : ClassTerm := ((c, term.1), term.2)

def allClassTerms (terms : List Term) : List ClassTerm :=
  terms.flatMap fun t => ([0, 1, 2, 3] : List ClassIndex).map (fun c => inClass c t)

def ClassRow.terms (r : ClassIndex) : ClassRow → List ClassTerm
  | .mono c u v | .filled c u v _ => [((c, u), 1), ((c, v), -1)]
  | .site c u v | .empty c u v _ _ => [((c, v), 1), ((c, u), -1)]
  | .zero c t | .zeroDonor c t => [((c, t), 1)]
  | .donorUpper t => [((r, t), 1)]
  | .donorLower t | .donorSlope t => [((r, t), -1)]
  | .purity u v w => allClassTerms (windowTerms u ++ windowTerms v ++ windowTerms w)
  | .dense ts _ _ => allClassTerms (ts.flatMap windowTerms)

def ClassRow.cost : ClassRow → Form
  | .site _ u v => (v.sub u).smul (1 / 4)
  | .filled _ u v _ => (u.sub v).smul (1 / 4)
  | .donorUpper _ => mass
  | .donorLower _ => mass.smul (-1)
  | .donorSlope t => (((least.add span).sub t).smul (1 / 4)).sub mass
  | .purity .. | .dense .. => least
  | _ => .const 0

structure ClassWeightedRow where
  row : ClassRow
  weight : ℚ
  gates : List Witness

def ClassWeightedRow.ok (cs : List Form) (r : ClassIndex) (row : ClassWeightedRow) : Bool :=
  decide (0 ≤ row.weight) && row.row.shapeOK r && allGatesOK cs row.row.gates row.gates

structure ClassCertificate where
  rows : List ClassWeightedRow
  zeroes : List (ClassPoint × Witness)
  bound : Witness

def ClassCertificate.terms (d : ClassCertificate) (r : ClassIndex) : List ClassTerm :=
  d.rows.flatMap fun wr => (wr.row.terms r).map fun t => (t.1, wr.weight * t.2)

def ClassCertificate.cost (d : ClassCertificate) : Form :=
  Form.sum (d.rows.map fun wr => wr.row.cost.smul wr.weight)

def ClassCertificate.cancelOK (d : ClassCertificate) (r : ClassIndex) : Bool :=
  let coeff := coefficient (d.terms r)
  ([0, 1, 2, 3] : List ClassIndex).all (fun c => decide (coeff (c, cutoff) = 1)) &&
    (d.terms r).all (fun t => decide (t.1.2 = cutoff ∨ coeff t.1 = 0) ||
      d.zeroes.any (fun z => decide (z.1 = t.1)))

def ClassCertificate.ok (d : ClassCertificate) (c : Cell) (r : ClassIndex) : Bool :=
  let cs := c.fourConstraints r
  d.rows.all (ClassWeightedRow.ok cs r) && d.cancelOK r &&
    d.zeroes.all (fun z => witnessOK cs ((Form.const 0).sub z.1.2) z.2) &&
    witnessOK cs (ramp.sub d.cost) d.bound

inductive ClassEvidence where
  | empty (witness : Witness)
  | rows (certificate : ClassCertificate)

def ClassEvidence.ok (c : Cell) (r : ClassIndex) : ClassEvidence → Bool
  | .empty ws => witnessOK (c.fourConstraints r) (.const (-1)) ws
  | .rows d => d.ok c r

structure CheckedFourStrip where
  cell : Cell
  label : ClassIndex
  caseAt : ℕ → ClassEvidence
  checked : ∀ h : ℕ, 1 ≤ h → h ≤ 12 → (caseAt h).ok (cell.withThreshold h) label = true

end Erdos361.Certificates.Row24Signed
