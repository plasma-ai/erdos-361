module

public import Erdos361.Certificates.Cert11A.Phase

/-!
# Kernel checker for labeled phase paths

`certOK Φ T c` checks the certificate `c` of one box for the path `Φ` and the target `T`.

* For each label, a walk over `[a₀, σ]` passes through host components and holes of the
  label: each component contains the point reached, each hole starts below it (or at it,
  once that point is covered), and the walk ends past `σ`. Then every point of the host lies
  in a component of the walk.
* For each start label, cuts of `(0, 1)` into segments. On a segment `(u, w)` the scale of
  a seat lies strictly between `seatLo` and `seatHi`, its extremes over the corners of the
  box and the ends of the segment. A seat is permitted if this interval meets a component of
  its label, and straddles `σ` if `seatLo < σ` and `σ < seatHi` of the seat above. The cap of
  a vertex is the longest run of permitted seats down from a straddling seat of its window
  `(lo, hi)`, whose ends must lie below `a₀` and above `σ`. The value of the segment is the
  largest total of caps with no two neighbours (`pathMax`).
* The bound: `a₁ ∑_η ∑ z (w - u) < T N m`.
-/

@[expose] public section

namespace Erdos361.Certificates.Cert11A

open Wedge

/-- An item of a host walk: a component `[x, y]` or the code of a hole. -/
inductive Item
  | comp (x y : ℚ)
  | hole (code : ℕ)

/-- The certificate of one box. -/
structure Cert where
  /-- The box. -/
  box : Box
  /-- The host walk of each label. -/
  hosts : List (List Item)
  /-- The seat window `(lo, hi)` of each vertex. -/
  windows : List (ℤ × ℤ)
  /-- The cuts of `(0, 1)` for each start label, ending at `1`. -/
  cuts : List (List ℚ)

/-- The window of vertex `v`. -/
def Cert.window (c : Cert) (v : ℕ) : ℤ × ℤ := c.windows.getD v (0, 0)

namespace Path

variable (Φ : Path) (B : Box)

/-- The walk from `pos` (covered if `incl`) through the items reaches past `σ`. -/
def walk (χ : ℕ) : ℚ → Bool → List Item → Bool
  | pos, incl, [] => decide (Φ.cutoff < pos) || (incl && decide (Φ.cutoff ≤ pos))
  | pos, _, .comp x y :: rest => decide (x ≤ pos) && decide (pos ≤ y) && walk χ y true rest
  | pos, incl, .hole c :: rest =>
    match Φ.hole B χ c with
    | some (l, r) => (decide (l < pos) || (incl && decide (l ≤ pos))) && walk χ r false rest
    | none => false

end Path

/-- Some component of the items meets the open interval `(lo, hi)`. -/
def permits (items : List Item) (lo hi : ℚ) : Bool :=
  items.any fun
    | .comp x y => decide (x < hi) && decide (lo < y)
    | .hole _ => false

/-- The least scale of seat `i` of vertex `v` over the box and the segment `(u, w)`. -/
def seatLo (B : Box) (v : ℕ) (i : ℤ) (u w : ℚ) : ℚ :=
  1 / 2 + min (-(sign v * (v / 2 : ℕ)) * B.b0) (-(sign v * (v / 2 : ℕ)) * B.b1) +
    min (min (sign v * u + i) (sign v * w + i) * B.a0)
      (min (sign v * u + i) (sign v * w + i) * B.a1)

/-- The largest scale of seat `i` of vertex `v` over the box and the segment `(u, w)`. -/
def seatHi (B : Box) (v : ℕ) (i : ℤ) (u w : ℚ) : ℚ :=
  1 / 2 + max (-(sign v * (v / 2 : ℕ)) * B.b0) (-(sign v * (v / 2 : ℕ)) * B.b1) +
    max (max (sign v * u + i) (sign v * w + i) * B.a0)
      (max (sign v * u + i) (sign v * w + i) * B.a1)

namespace Path

variable (Φ : Path) (c : Cert)

/-- The number of permitted seats `i, i - 1, …` before the first that is not, up to `n`. -/
def runDown (η v : ℕ) (u w : ℚ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n + 1, i =>
    if permits (c.hosts.getD (Φ.label η v i) []) (seatLo c.box v i u w) (seatHi c.box v i u w)
    then runDown η v u w n (i - 1) + 1 else 0

/-- The longest run down from a straddling seat among the `n` seats from `i`, for the
window's lower end `lo`. -/
def capFrom (η v : ℕ) (u w : ℚ) (lo : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n + 1, i =>
    max
      (if decide (seatLo c.box v i u w < Φ.cutoff) &&
          decide (Φ.cutoff < seatHi c.box v (i + 1) u w)
        then Φ.runDown c η v u w (i - lo).toNat i else 0)
      (capFrom η v u w lo n (i + 1))

/-- The cap of vertex `v` on the segment `(u, w)`. -/
def cap (η v : ℕ) (u w : ℚ) : ℕ :=
  Φ.capFrom c η v u w (c.window v).1 ((c.window v).2 - (c.window v).1 - 1).toNat
    ((c.window v).1 + 1)

/-- The window of vertex `v` ends below `a₀` and above `σ` on the segment `(u, w)`. -/
def endsOK (v : ℕ) (u w : ℚ) : Bool :=
  decide (seatHi c.box v (c.window v).1 u w ≤ c.box.a0) &&
    decide (Φ.cutoff ≤ seatLo c.box v (c.window v).2 u w)

end Path

/-- The largest total at most the weights with no two neighbours both positive, after the
best totals `p2` and `p1` of the vertices before. -/
def pathMax : List ℕ → ℕ → ℕ → ℕ
  | [], _, p1 => p1
  | x :: xs, p2, p1 => pathMax xs p1 (max p1 (p2 + x))

namespace Path

variable (Φ : Path) (c : Cert)

/-- The segments from `u` with their values. -/
def segments (η : ℕ) : ℚ → List ℚ → List (ℚ × ℕ)
  | _, [] => []
  | u, w :: rest =>
    (w, pathMax ((List.range Φ.size).map fun v => Φ.cap c η v u w) 0 0) ::
      segments η w rest

/-- The cuts from `u` increase to `1`, and every window passes on every segment. -/
def cutsOK (η : ℕ) : ℚ → List ℚ → Bool
  | u, [] => decide (u = 1)
  | u, w :: rest =>
    decide (u < w) && (List.range Φ.size).all (fun v => Φ.endsOK c v u w) && cutsOK η w rest

/-- The test of the certificate of a box against the target `T`. -/
def certOK (T : ℚ) : Bool :=
  decide (0 < Φ.labels) && decide (0 < c.box.a0) &&
    (List.range Φ.labels).all (fun χ => Φ.walk c.box χ c.box.a0 false (c.hosts.getD χ [])) &&
    (List.range Φ.labels).all (fun η => Φ.cutsOK c η 0 (c.cuts.getD η [])) &&
    decide (c.box.a1 * ((List.range Φ.labels).map fun η =>
      stepSum 0 (Φ.segments c η 0 (c.cuts.getD η []))).sum < T * Φ.size * Φ.labels)

end Path

end Erdos361.Certificates.Cert11A
