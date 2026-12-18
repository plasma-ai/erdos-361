module

public import Erdos361.Certificates.Cert11A.Checker
public import Erdos361.Certificates.Cert11A.Donor
public import Erdos361.Certificates.Wedge.Checker

/-!
# The ternary path of Certificate 11.A

The donor type `(3, 1)` at the join `σ = 59/140` with target `1/10` uses
the donor path `donorPath 3 2 1` with mass above
`c₀`. Labels are residues modulo `3` scaled so that `x_n` has label `1`, and so has the
donor's top `β_n`, though no seat depends on it. The two vertices are the starts `r` and
`n - r`. On a box, the host of label `χ` loses the holes `((1 - U_h)/k, (1 - L_h)/k)` for
`2 ≤ h ≤ 8` and `1 ≤ k ≤ 8` with `h + k χ ≡ 0 (mod 3)`, where `L_h = (h - 2) a₁ + 2 b₁ - 6 c₀`
and `U_h = 2 a₀ + (h - 2) b₀ + 6 c₀`, and the donor gap: `(b₁, (1 - 4 a₁)/3)` for label `1`
and `(a₀, (1 - 4 a₁)/3)` for the others.

The boxes form one split tree over `23/196 ≤ a ≤ 17/140`, clipped at every node to the
`β`-range `a + 3 c₀ ≤ β ≤ (1 - 2a - 6c₀)/4`.
-/

@[expose] public section

namespace Erdos361.Certificates.Cert11A

open Wedge

/-- The ternary path: three labels, two vertices, `x_n` and `β_n` of label `1`, at the join. -/
def ternary : Path := donorPath 3 2 1 cutoff minMass

/-- The `β`-range `[a₀ + 3c₀, (1 - 2a₀ - 6c₀)/4]` for `a ∈ [a₀, a₁]`. -/
def clip (a0 : ℚ) : ℚ × ℚ := (a0 + 3 * minMass, (1 - 2 * a0 - 6 * minMass) / 4)

/-- The box with its `β`-range cut to the range that `clip` allows. -/
def clipped (B : Box) : Box := ⟨B.a0, B.a1, max B.b0 (clip B.a0).1, min B.b1 (clip B.a0).2⟩

/-- The leaf at the end of a path: clip and halve at every node, and clip at the leaf. -/
def descend (B : Box) : List Dir → Box
  | [] => clipped B
  | d :: p => descend ((clipped B).half d) p

/-- The root box: `a ∈ [23/196, 17/140]` with the `β`-range of `clip`. -/
def rootBox : Box := ⟨23 / 196, 17 / 140, (clip (23 / 196)).1, (clip (23 / 196)).2⟩

/-- The test of the leaf at the end of `path`: the certificate with the host walks, windows
and cuts passes on the leaf box. -/
def leafOK (path : List Dir) (hosts : List (List Item)) (windows : List (ℤ × ℤ))
    (cuts : List (List ℚ)) : Bool :=
  ternary.certOK ⟨descend rootBox path, hosts, windows, cuts⟩ (1 / 10)

/-- A leaf whose test passes. -/
def Passing (path : List Dir) : Prop := ∃ hosts windows cuts, leafOK path hosts windows cuts = true

/-- The paths of the leaves form a split tree of depth at most 24, and every leaf passes. -/
def TreeOK : Prop := ∃ ps : List (List Dir), complete 24 ps = true ∧ ∀ p ∈ ps, Passing p

/-- The tree passes if the paths of a list of passing leaves form a split tree. -/
theorem treeOK_of_leaves (ls : List {p // Passing p})
    (h : complete 24 (ls.map Subtype.val) = true) : TreeOK :=
  ⟨ls.map Subtype.val, h, by
    simp only [List.mem_map]
    rintro _ ⟨l, -, rfl⟩
    exact l.2⟩

end Erdos361.Certificates.Cert11A
