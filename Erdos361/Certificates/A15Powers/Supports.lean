module

public import Erdos361.Certificates.Kernel
public import Mathlib.Basic.Real.Basic

/-! # Normalized supports for the A15 power gates

The pure-six order-16 and pure-eight order-19 inputs have rank three. Their labels
are `{0, x, y}` with `0 < x < y < e`, after multiplying by a unit to normalize the
target. The score is computed with the per-label packing and symmetric caps.
-/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

/-- The fixed parameters of an exceptional power quotient. -/
structure Gate where
  /-- The order and normalized target. -/
  order : ℕ
  /-- The normalized target representative. -/
  target : ℕ
  /-- The arity of the word that omits the target. -/
  arity : ℕ
  /-- The maximum power used for physical tails. -/
  tailLimit : ℕ
  /-- The least permitted scale. -/
  scaleLo : NQ
  /-- The upper scale for unshortened tails. -/
  scaleHi : NQ
  /-- The occupied pair lower bound in fiber units. -/
  pair : NQ
  /-- The physical counting cutoff. -/
  cutoff : NQ
  /-- The upper bound on the sum of the label widths, before dividing by the order. -/
  total : NQ
  /-- An independent enclosing cutoff on each sampled input, when available. -/
  fixedSample : Option NQ

/-- The order-16 pure-six gate, using the larger counting cutoff `7/23`. -/
def six : Gate :=
  ⟨16, 8, 6, 6, NQ.ofFrac 1 55, NQ.ofFrac 1223 29260,
    NQ.ofFrac 20 11, NQ.ofFrac 7 23, NQ.ofFrac 3813 5060, none⟩

/-- The order-19 pure-eight gate at the geometric join. -/
def eight : Gate :=
  ⟨19, 1, 8, 19, NQ.ofFrac 1 40, NQ.ofFrac 1223 29260,
    NQ.ofFrac 10 7, NQ.ofFrac 921 3080, NQ.ofFrac 45747 49280, none⟩

/-- The residues of the sums of `h` labels in the normalized quotient. -/
def power (e : ℕ) (core : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | h + 1 => ((power e core h).flatMap fun z => core.map fun r =>
      Nat.mod (Nat.add z r) e).eraseDups

/-- A proper divisor shift is a period if it maps every represented residue to another one. -/
def period (e : ℕ) (word : List ℕ) (d : ℕ) : Bool :=
  word.all fun z => word.contains (Nat.mod (Nat.add z d) e)

/-- The candidate support omits the target and has no nonzero divisor shift preserving it. -/
def coreOK (g : Gate) (x y : ℕ) : Bool :=
  let word := power g.order [0, x, y] g.arity
  !(word.contains g.target) &&
    (List.range' 1 (g.order - 1)).all fun d =>
      !(Nat.beq (Nat.mod g.order d) 0 && period g.order word d)

/-- Upper height for tails in the `h`-fold sum. The shortened branch uses the least scale,
where its negative affine slope is largest. The other branch uses the largest scale. -/
def height (g : Gate) (h : ℕ) : NQ :=
  let k := Nat.div h 2
  let slopeTest := NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))
  let sampleHeight (a : NQ) := match g.fixedSample with
    | some t => NQ.nsmul h t
    | none => NQ.divNat (NQ.nsmul h (NQ.add (NQ.ofNat 1) a)) g.arity
  if NQ.le (NQ.ofNat 1) slopeTest then
    NQ.tsub (sampleHeight g.scaleLo)
      (NQ.nsmul k (NQ.mul g.pair g.scaleLo))
  else
    sampleHeight g.scaleHi

/-- The residue that must hold a tail to complement `m` copies of `r`. -/
def complement (g : Gate) (m r : ℕ) : ℕ :=
  Nat.mod (Nat.sub (Nat.add g.order g.target) (Nat.mod (Nat.mul m r) g.order)) g.order

/-- The allowed physical lower endpoint of one residue class: the least scale, or the floor
forced by a tail and a complementary pure word. -/
inductive Floor (g : Gate) (core : List ℕ) (r : ℕ) : ℝ → Prop
  | scale : Floor g core r g.scaleLo.val
  | tail {h m : ℕ} : 2 ≤ h → h ≤ g.tailLimit → 1 ≤ m → m ≤ g.order →
      complement g m r ∈ power g.order core h →
      Floor g core r ((NQ.divNat (NQ.tsub (NQ.ofNat 1) (height g h)) m).val : ℝ)

/-- The physical rows used in the finite check. A certified lower endpoint bounds the width
by packing. If the residue can hit the target by a pure word, its symmetric interval bound
also applies. Widths are in units of `n/e`. -/
def WidthRows (g : Gate) (core : List ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ r < g.order, ∀ f, Floor g core r f →
    w r ≤ max ((g.cutoff.val : ℝ) - f) 0) ∧
  (∀ r < g.order, ∀ f, Floor g core r f → ∀ k : ℕ, 2 ≤ k → k ≤ g.order →
    k * r % g.order = g.target →
    w r ≤ max (max ((g.cutoff.val : ℝ) - 1 / k) (1 / k - f)) 0)

end Erdos361.Certificates.A15Powers
