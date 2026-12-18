module

public import Erdos361.Certificates.Row24Signed.X7Checker

/-! # Emptiness checks on the closed sliver triangle -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def sliverTypes : List X7Type :=
  [⟨1, 1, 0⟩, ⟨1, 2, 0⟩, ⟨1, 3, 0⟩, ⟨1, 4, 0⟩, ⟨1, 5, 0⟩, ⟨1, 6, 0⟩, ⟨1, 7, 0⟩,
    ⟨2, 1, 0⟩, ⟨2, 1, 1⟩, ⟨2, 2, 0⟩, ⟨2, 2, 1⟩, ⟨2, 3, 0⟩, ⟨2, 3, 1⟩,
    ⟨3, 1, 0⟩, ⟨3, 1, 1⟩, ⟨3, 1, 2⟩, ⟨3, 2, 0⟩, ⟨3, 2, 1⟩, ⟨3, 2, 2⟩,
    ⟨4, 1, 0⟩, ⟨4, 1, 1⟩, ⟨4, 1, 2⟩, ⟨4, 1, 3⟩,
    ⟨5, 1, 0⟩, ⟨5, 1, 1⟩, ⟨5, 1, 2⟩, ⟨5, 1, 3⟩, ⟨5, 1, 4⟩,
    ⟨6, 1, 0⟩, ⟨6, 1, 1⟩, ⟨6, 1, 2⟩, ⟨6, 1, 3⟩, ⟨6, 1, 4⟩, ⟨6, 1, 5⟩,
    ⟨7, 1, 0⟩, ⟨7, 1, 1⟩, ⟨7, 1, 2⟩, ⟨7, 1, 3⟩, ⟨7, 1, 4⟩, ⟨7, 1, 5⟩, ⟨7, 1, 6⟩]

def sliverWidth : Form := ((Form.const 1).add (least.smul 4)).sub (cutoff.smul 3)

def sliverTriangle : List Form :=
  [((least.smul 77).add (cutoff.smul 24)).sub (.const 18),
    ((cutoff.smul 4).sub (.const 1)).sub (least.smul 8),
    (Form.const (4 / 9)).sub cutoff]

def X7Type.sliverArities (ty : X7Type) : List ℕ :=
  (List.range' (2 * ty.k) (13 - 2 * ty.k)).filter (fun h => decide (h * ty.residue % ty.d = 0))

def sliverFloor (soft : Bool) : List Form :=
  let e := span.sub sliverWidth
  let r := ramp.sub least
  if soft then [e, (mass.add (e.smul (1 / 8))).sub r]
  else [sliverWidth.sub span, mass.sub r]

def X7Type.sliverConstraints (ty : X7Type) (q : ℕ) (soft : Bool) : List Form :=
  sliverTriangle ++
  [span.sub (mass.smul (ty.d * ty.k)), (mass.smul (ty.d * (ty.k + 1))).sub span,
    (cutoff.sub (least.smul 4)).sub span, mass, (Form.const 1).sub mass, (Form.const 1).sub span] ++
  sliverFloor soft ++ ty.sliverArities.map (ty.cut q) ++ [least, cutoff, mass, span]

structure SliverCut (ty : X7Type) where
  evidence : ℕ → Bool → Witness
  checked : ∀ q ≤ 11, ∀ soft, witnessOK (ty.sliverConstraints q soft) (.const (-1)) (evidence q soft) = true

end Erdos361.Certificates.Row24Signed
