module

public import Erdos361.Certificates.Row25High.Word
public import Erdos361.Certificates.Row25Upper.Checker

/-! # The physical checks attached to each High dual -/

@[expose] public section

namespace Erdos361.Certificates.Row25High

open Row25Upper

/-- The donor alternative under which a dual is used. -/
inductive DonorScope where
  | general
  | narrow (i : ℕ)
  | typed (i d k : ℕ)
deriving DecidableEq

/-- The pair alternative under which a dual is used. -/
inductive PairScope where
  | general
  | bounded (j : ℕ) (cap : ℚ)
  | growing (i j h k : ℕ)
deriving DecidableEq

/-- The coefficient of one window in a single-slot row. -/
def slotCoeff (i n : ℕ) : ℤ := if n = i then 1 else 0

/-- The coefficient of one window in a donor-prefix row. -/
def prefixCoeff (i n : ℕ) : ℤ := if i ≤ n then 1 else 0

/-- The stored coefficients are the coefficients of the physical inequality. -/
def Row.coeffOK (r : Row) (size : ℕ) (coeff : ℕ → ℤ) : Bool :=
  (List.range size).all fun i => decide (r.coefficient i = coeff i)

/-- Read the shorter input and its host ratio for a four-plus-one row. -/
def mixedInput (word : List ℕ) (ratios : List ℚ) (half : Bool) : Option (ℕ × ℚ) :=
  match occupied word, ratios, half with
  | [(0, 4), (j, 1)], [top, ratio], false => if top = 1 then some (j, ratio) else none
  | _, _, _ => none

/-- The indices and counts of a pair split. -/
structure PairInput where
  i : ℕ
  j : ℕ
  h : ℕ
  k : ℕ

/-- Read a pair split from the occupied positions of its word. -/
def pairInput (word : List ℕ) : Option PairInput :=
  match occupied word with
  | [(i, h), (j, k)] => some ⟨i, j, h, k⟩
  | _ => none

/-- Check geometry and caps for one physical row under the active alternatives. -/
def Row.physicalOK (r : Row) (c : Cell) (donor : DonorScope) (pair : PairScope) : Bool :=
  match r.rule with
  | .host i => decide (i < c.size ∧ c.hostBound i ≤ r.cap) && r.coeffOK c.size (slotCoeff i)
  | .top => decide (c.scaleHi / 4 ≤ r.cap) && r.coeffOK c.size (slotCoeff 0)
  | .pad i => decide (0 < i ∧ i < c.size ∧ 0 ≤ r.cap) &&
      r.coeffOK c.size (fun n => slotCoeff i n - slotCoeff (i - 1) n)
  | .pure i p q h δ => decide (p = 1 ∧ q = 1) && pureOK c i h δ r.cap &&
      r.coeffOK c.size (slotCoeff i)
  | .fivefold => decide (c.size = 4 ∧ firstCost c none ≤ r.cap) && firstOK c none &&
      r.coeffOK c.size (slotCoeff 1)
  | .sevenfold => decide (c.size = 4 ∧ secondCost c none ≤ r.cap) && secondOK c none &&
      r.coeffOK c.size (slotCoeff 2)
  | .adjacentSixfold => decide (c.size = 4 ∧ middleCost c .paired ≤ r.cap) &&
      r.coeffOK c.size (pairCoeff 1 2 1 1)
  | .trimmedSecond => decide (c.size = 4 ∧ trimmedSecondCost c ≤ r.cap) &&
      r.coeffOK c.size (pairCoeff 0 2 4 1)
  | .mixed word ratios half =>
      match mixedInput word ratios half with
      | some (j, ratio) => mixed41OK c j ratio r.cap && r.coeffOK c.size (pairCoeff 0 j 4 1)
      | none => false
  | .donor i => decide (i < c.size) && donorOK c i r.cap && r.coeffOK c.size (prefixCoeff i)
  | .donorLow i => decide (i < c.size ∧ donor = .narrow i ∧ c.spanBound i / 8 ≤ r.cap) &&
      r.coeffOK c.size (prefixCoeff i)
  | .donorType i d k => decide (i < c.size ∧ donor = .typed i d k) && donorTypeOK c i d k r.cap &&
      r.coeffOK c.size (prefixCoeff i)
  | .short _ =>
      match pair with
      | .bounded j cap => decide (j < c.size ∧ cap ≤ r.cap) && r.coeffOK c.size (slotCoeff j)
      | _ => false
  | .growing _ half =>
      match pair, half with
      | .growing i j h k, false => decide (i < c.size ∧ j < c.size ∧ c.scaleHi ≤ r.cap) &&
          r.coeffOK c.size (pairCoeff i j h k)
      | _, _ => false
  | .donorWord i d k word alloc half =>
      decide (donor = .typed i d k) && donorWordOK c i d k word alloc half r.cap &&
        r.coeffOK c.size (fun j => (wordCoefficient half word j : ℤ))

/-- Read the shorter-window cap from the bounded half of a pair split. -/
def shortCap (rows : Dual) : ℚ :=
  ((rows.find? fun r => match r.rule with
    | .short _ => true
    | _ => false).map Row.cap).getD 0

/-- Check the rows of a direct or pair-split branch. -/
def Branch.physicalOK (proof : Branch) (c : Cell) (donor : DonorScope) : Bool :=
  match proof with
  | .direct rows => rows.all (fun r => r.physicalOK c donor .general)
  | .pair word bounded growing =>
      match pairInput word with
      | some input =>
          let cap := shortCap bounded
          shortOK c input.i input.j input.h input.k cap &&
            bounded.all (fun r => r.physicalOK c donor (.bounded input.j cap)) &&
            growing.all (fun r => r.physicalOK c donor (.growing input.i input.j input.h input.k))
      | none => false

/-- Check the physical inequalities in all donor and pair alternatives. -/
def Cell.physicalOK (c : Cell) : Bool :=
  match c.proof with
  | .empty => true
  | .branch proof => proof.physicalOK c .general
  | .donor i narrow cases =>
      narrow.physicalOK c (.narrow i) &&
        cases.all (fun r => r.2.2.physicalOK c (.typed i r.1 r.2.1))

/-- A complete High certificate checks both physical rows and rational dual arithmetic. -/
def Cell.checked (c : Cell) : Bool :=
  c.valid && c.physicalOK

end Erdos361.Certificates.Row25High
