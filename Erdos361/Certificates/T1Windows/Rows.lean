module

public import Erdos361.Certificates.Kernel
public import Mathlib.Basic.Real.Basic

/-! # The reverse-window rows for the order-five bound -/

@[expose] public section

namespace Erdos361.Certificates.T1Windows

/-- The strip endpoints and the exclusion heights at successive odd orders starting at five. -/
structure Strip where
  left : NQ
  right : NQ
  ceilings : List NQ

/-- A choice of a common cap for each pair, starting at the shortest index of the second half.
Zero denotes the packing estimate. The flag selects the packing bound for a central slot. -/
structure Plan where
  k : ℕ
  pairs : List ℕ
  centralPacking : Bool

/-- An affine piece of an accepted scale cell, including the chosen cutoffs after trimming. -/
structure Piece where
  lo : NQ
  hi : NQ
  trimLo : NQ
  trimHi : NQ
  plan : Plan

/-- A multiple of the minimum scale, with an optional positive part for physical packing. -/
structure Term where
  rate : NQ
  cut : Option ℕ

/-- The rate allowed by an odd stabilizer threshold. -/
def rate (d : ℕ) : NQ := NQ.ofFrac (d + 1) (2 * d)

/-- The budget term for the shorter member of an ordinary reverse pair, with zero-based index. -/
def pairTerm (j d : ℕ) : Term :=
  if d = 0 then ⟨NQ.ofFrac 1 2, some (j + 1)⟩ else ⟨rate d, none⟩

/-- The residual prefix, optional central term, and all ordinary pair terms. -/
def Plan.terms (p : Plan) : List Term :=
  let middle : List Term := if p.k % 2 = 0 then [] else if p.centralPacking then
    [⟨NQ.ofNat 0, some (p.k / 2 + 1)⟩] else [⟨NQ.ofFrac 2 7, none⟩]
  ⟨NQ.ofNat 0, some (p.k + 1)⟩ :: middle ++
    (p.pairs.zipIdx ((p.k + 1) / 2)).map (fun (d, j) => pairTerm j d)

/-- Each term contributes its rate times the scale and any occupied space above its floor. -/
noncomputable def Term.eval (t : Term) (a s : ℝ) : ℝ :=
  (t.rate.val : ℝ) * a + (t.cut.elim 0 fun j => max 0 (s - (j : ℝ) * a))

/-- The maximum prefix mass, including the cost of trimming and the residual prefix. -/
noncomputable def Plan.bound (p : Plan) (c a s : ℝ) : ℝ :=
  c - s + (p.terms.map (fun t => t.eval a s)).sum

/-- The two- or three-copy gate at quotient order `e` and trial threshold `d`. -/
def copies (e d : ℕ) : ℕ := if d ≤ 2 * e then 2 else 3

/-- Coefficients for the affine gate `L*s ≤ R*a + 2*d*C` at the shorter cutoff `s-j*a`. -/
def gateLeft (e d : ℕ) : ℕ := 2 * d * copies e d

/-- The coefficient of the scale on the right of the conductor gate. -/
def gateRight (j e d : ℕ) : ℕ := (2 * d * j + d + e) * copies e d

/-- Each ordinary pair's threshold has an exclusion height at every relevant odd order,
and the donor at its shorter cutoff meets the corresponding conductor gate. -/
def Gates (strip : Strip) (p : Plan) (a s : ℝ) : Prop :=
  ∀ st ∈ p.pairs.zipIdx ((p.k + 1) / 2), st.1 ≠ 0 →
    (5 ≤ st.1 ∧ st.1 % 2 = 1 ∧ st.1 ≤ 5 + 2 * strip.ceilings.length) ∧
    ∀ ce ∈ strip.ceilings.zipIdx, 5 + 2 * ce.2 < st.1 →
      (gateLeft (5 + 2 * ce.2) st.1 : ℝ) * s ≤
        (gateRight st.2 (5 + 2 * ce.2) st.1 : ℝ) * a + 2 * st.1 * (ce.1.val : ℝ)

/-- A certified reverse-window plan and trimmed cutoff for the given minimum scale. -/
def Valid (strip : Strip) (p : Plan) (a s : ℝ) : Prop :=
  1 ≤ p.k ∧ p.pairs.length = p.k / 2 ∧ 0 ≤ s ∧ s ≤ strip.right.val ∧
  4 * s ≤ 1 + ((2 * p.k - 1 : ℕ) : ℝ) * a ∧ Gates strip p a s ∧
  p.bound strip.right.val a s ≤ (2 * (strip.left.val : ℝ) - 1 / 4) / 5

end Erdos361.Certificates.T1Windows
