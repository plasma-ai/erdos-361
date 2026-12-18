module

public import Erdos361.Certificates.Wedge.Phase

/-!
# Kernel checker for the wedge boxes

Two checks together cover the wedge.

* `complete` checks that the paths of a root are the leaves of a split tree. A leaf box is
  the root cell, clipped to the admissible `β`-range and halved along its path
  (`Box.descend`).
* `leafOK` checks the certificate of one leaf box. The certificate gives a denominator `d`
  that makes the box integral, the host components with holes that cover their gaps, and
  cuts of `(0, a₁)` into segments. On natural numbers in units of `1/d`, with every scale
  raised by `1/2`, the checker bounds on each segment the seats each vertex can hold: a run
  of seats that each meet a component at some time of the segment, ending at a seat that
  straddles `σ` at some time of the segment. A dynamic program gives the largest total
  under the pair rule, and the integral of the resulting step function must be below
  `N/10`.

The segments are computed all at once: a number holds one 32-bit lane per segment, and one
operation on natural numbers acts on every lane.

The dynamic program uses the pair rule in the shape that holds on the wedge: vertices next
to each other never both hold seats, and vertices `2i` and `2i - 3` hold at most one seat
each when both hold seats. `certOK` checks the two inequalities on the box that give this
shape.
-/

@[expose] public section

namespace Erdos361.Certificates.Wedge

/-- A split of a box: the lower or upper half of `a` (`A`, `a`) or of `β` (`B`, `b`). -/
inductive Dir
  | A
  | a
  | B
  | b
  deriving DecidableEq

/-- The `β`-range `[lo, hi]` allowed for `a ∈ [a₀, a₁]`. -/
def clip (a0 a1 : ℚ) : ℚ × ℚ :=
  (max (a0 + 2 * max minMass ((1 - 8 * a1) / 6))
      (max ((1 + 6 * max minMass ((1 - 8 * a1) / 6)) / 4 - a1) ((1 - 6 * a1) / 2)),
    min ((1 - 4 * a0) / 3)
      (min ((1 - 4 * a0 - 6 * max minMass ((1 - 8 * a1) / 6)) / 3) ((1 - 2 * a0) / 5)))

namespace Box

/-- The box with its `β`-range cut to the range that `clip` allows. -/
def clipped (B : Box) : Box :=
  ⟨B.a0, B.a1, max B.b0 (clip B.a0 B.a1).1, min B.b1 (clip B.a0 B.a1).2⟩

/-- One half of a box. -/
def half (B : Box) : Dir → Box
  | .A => ⟨B.a0, (B.a0 + B.a1) / 2, B.b0, B.b1⟩
  | .a => ⟨(B.a0 + B.a1) / 2, B.a1, B.b0, B.b1⟩
  | .B => ⟨B.a0, B.a1, B.b0, (B.b0 + B.b1) / 2⟩
  | .b => ⟨B.a0, B.a1, (B.b0 + B.b1) / 2, B.b1⟩

/-- The leaf at the end of a path: clip and halve at every node, and clip at the leaf. -/
def descend (B : Box) : List Dir → Box
  | [] => B.clipped
  | d :: p => (B.clipped.half d).descend p

end Box

/-- Root cell `k` of the 68 equal cells of `a ∈ [7/60, 23/196]`, with the `β`-range of
`clip`. -/
def rootBox (k : ℕ) : Box :=
  ⟨7 / 60 + (23 / 196 - 7 / 60) * k / 68, 7 / 60 + (23 / 196 - 7 / 60) * (k + 1) / 68,
    (clip (7 / 60 + (23 / 196 - 7 / 60) * k / 68)
      (7 / 60 + (23 / 196 - 7 / 60) * (k + 1) / 68)).1,
    (clip (7 / 60 + (23 / 196 - 7 / 60) * k / 68)
      (7 / 60 + (23 / 196 - 7 / 60) * (k + 1) / 68)).2⟩

/-- The tails of the paths that start with `d`. -/
def subpaths (d : Dir) (ps : List (List Dir)) : List (List Dir) :=
  ps.filterMap fun
    | e :: q => if e = d then some q else none
    | [] => none

/-- The paths are the leaves of a split tree of depth at most `n`: the empty path alone, or
paths that all start with a split of the same coordinate, whose tails on each side are again
the leaves of a split tree. -/
def complete : ℕ → List (List Dir) → Bool
  | _, [[]] => true
  | 0, _ => false
  | n + 1, ps =>
    (ps.all (fun p => p.head? == some .A || p.head? == some .a) &&
        complete n (subpaths .A ps) && complete n (subpaths .a ps)) ||
      (ps.all (fun p => p.head? == some .B || p.head? == some .b) &&
        complete n (subpaths .B ps) && complete n (subpaths .b ps))

/-- The box, the join and `1/2` in units of `1/d`. -/
structure Frame where
  /-- `a₀ d`. -/
  a0 : ℕ
  /-- `a₁ d`. -/
  a1 : ℕ
  /-- `b₀ d`. -/
  b0 : ℕ
  /-- `b₁ d`. -/
  b1 : ℕ
  /-- `σ d`. -/
  s : ℕ
  /-- `d/2`. -/
  half : ℕ

/-- The box of a frame with denominator `d`. -/
def Frame.box (F : Frame) (d : ℕ) : Box := ⟨F.a0 / d, F.a1 / d, F.b0 / d, F.b1 / d⟩

/-- The certificate of one leaf box. -/
structure Cert where
  /-- The number of vertices of the scheme. -/
  n : ℕ
  /-- A common denominator of the box, the join and `1/2`. -/
  d : ℕ
  /-- The box, the join and `1/2` in units of `1/d`. -/
  frame : Frame
  /-- The host components `[x, y]` in units of `1/d`, each with the holes that cover the
  gap after it. -/
  comps : List (ℕ × ℕ × List ℕ)
  /-- The cuts of `(0, a₁)` into segments, in units of `1/d`. -/
  cuts : List ℕ

namespace Kernel

/-- Hole `0` is the donor gap `(b₁, (1 - 4 a₁)/3)`; hole `1 + 8 (h - 4) + (k - 1)` is
`((1 - U_h)/k, (1 - L_h)/k)`. -/
def hole (B : Box) (j : ℕ) : ℚ × ℚ :=
  if j = 0 then (B.b1, (1 - 4 * B.a1) / 3) else
    ((1 - B.holeUpper (4 + (j - 1) / 8)) / ((1 + (j - 1) % 8 : ℕ) : ℚ),
      (1 - B.holeLower (4 + (j - 1) / 8)) / ((1 + (j - 1) % 8 : ℕ) : ℚ))

/-- The holes of a chain cover the points above `lo` (and `lo` itself unless `first`) and
below `hi`: each starts below the reach of the previous, and the last reaches `hi`. -/
def gapOK (B : Box) (hi : ℚ) : Bool → ℚ → List ℕ → Bool
  | _, _, [] => false
  | first, lo, j :: rest =>
    Nat.blt j 41 && (if first then decide ((hole B j).1 ≤ lo) else decide ((hole B j).1 < lo)) &&
      (decide (hi ≤ (hole B j).2) || gapOK B hi false (hole B j).2 rest)

/-- Consecutive components `[x, y]`, in units of `1/d`, with holes over each gap, the last
ending at `σ`. -/
def compsOK (B : Box) (d : ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => false
  | [(x, y, _)] => decide (x ≤ y) && decide ((y : ℚ) = cutoff * d)
  | (x, y, g) :: (x', y', g') :: rest =>
    decide (x ≤ y) && gapOK B ((x' : ℚ) / d) true ((y : ℚ) / d) g &&
      compsOK B d ((x', y', g') :: rest)

/-- The components start at `a₀` and cover the host. -/
def hostOK (B : Box) (d : ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => false
  | (x, y, g) :: rest => decide ((x : ℚ) = B.a0 * d) && compsOK B d ((x, y, g) :: rest)

/-- A seat `m` as `(true, n)` for `m = n` and `(false, n)` for `m = -n`. -/
abbrev Seat := Bool × ℕ

/-- The seat above. -/
def up : Seat → Seat
  | (true, n) => (true, Nat.succ n)
  | (false, 0) => (true, 1)
  | (false, n + 1) => (false, n)

/-- The seat below. -/
def down : Seat → Seat
  | (true, n + 1) => (true, n)
  | (true, 0) => (false, 1)
  | (false, n) => (false, Nat.succ n)

/-- Vertex `i` is even. -/
def isEven (i : ℕ) : Bool := Nat.beq (Nat.mod i 2) 0

/-- The added part of `loW`: `d`, then `⌊i/2⌋ b₀` for odd `i` and `m a₀` for `m ≥ 0`. -/
def loAdd (F : Frame) (i : ℕ) (m : Seat) : ℕ :=
  Nat.add (Nat.add F.half F.half)
    (Nat.add (cond (isEven i) 0 (Nat.mul (Nat.div i 2) F.b0)) (cond m.1 (Nat.mul m.2 F.a0) 0))

/-- The subtracted part of `loW`: `⌊i/2⌋ b₁` for even `i` and `|m| a₁` for `m < 0`. -/
def loSub (F : Frame) (i : ℕ) (m : Seat) : ℕ :=
  Nat.add (cond (isEven i) (Nat.mul (Nat.div i 2) F.b1) 0) (cond m.1 0 (Nat.mul m.2 F.a1))

/-- The added part of `hiW`: `d`, then `⌊i/2⌋ b₁` for odd `i` and `m a₁` for `m ≥ 0`. -/
def hiAdd (F : Frame) (i : ℕ) (m : Seat) : ℕ :=
  Nat.add (Nat.add F.half F.half)
    (Nat.add (cond (isEven i) 0 (Nat.mul (Nat.div i 2) F.b1)) (cond m.1 (Nat.mul m.2 F.a1) 0))

/-- The subtracted part of `hiW`: `⌊i/2⌋ b₀` for even `i` and `|m| a₀` for `m < 0`. -/
def hiSub (F : Frame) (i : ℕ) (m : Seat) : ℕ :=
  Nat.add (cond (isEven i) (Nat.mul (Nat.div i 2) F.b0) 0) (cond m.1 0 (Nat.mul m.2 F.a0))

/-- `seatLo` of seat `m` of vertex `i`, in units of `1/d` and raised by `1/2`. -/
def loW (F : Frame) (i : ℕ) (m : Seat) : ℕ := Nat.sub (loAdd F i m) (loSub F i m)

/-- `seatHi` of seat `m` of vertex `i`, in units of `1/d` and raised by `1/2`. -/
def hiW (F : Frame) (i : ℕ) (m : Seat) : ℕ := Nat.sub (hiAdd F i m) (hiSub F i m)

/-- `σ + ⌊i/2⌋ b₁` for even `i` and `σ + a₁` for odd `i`, in units of `1/d`. -/
def topA (F : Frame) (i : ℕ) : ℕ :=
  cond (isEven i) (Nat.add F.s (Nat.mul (Nat.div i 2) F.b1)) (Nat.add F.s F.a1)

/-- `1/2` for even `i` and `1/2 + ⌊i/2⌋ b₀` for odd `i`, in units of `1/d`. -/
def topB (F : Frame) (i : ℕ) : ℕ :=
  cond (isEven i) F.half (Nat.add F.half (Nat.mul (Nat.div i 2) F.b0))

/-- The largest seat whose lower end reaches `σ` at some time in `[0, a₁]`. -/
def top (F : Frame) (i : ℕ) : Seat :=
  cond (Nat.ble (topB F i) (topA F i)) (true, Nat.div (Nat.sub (topA F i) (topB F i)) F.a0)
    (false, Nat.div (Nat.sub (Nat.add (Nat.sub (topB F i) (topA F i)) F.a1) 1) F.a1)

/-- The upper end `h` (raised by `1/2`) of a seat of vertex `i` never reaches `a₀` in
`[0, a₁]`. -/
def never (F : Frame) (i : ℕ) (h : ℕ) : Bool :=
  cond (isEven i) (Nat.blt (Nat.add h F.a1) (Nat.add F.a0 F.half))
    (Nat.blt h (Nat.add F.a0 F.half))

/-- At most `n` seats down from `m`, stopping at the first that never reaches `a₀`, as
raised ends `(lo, hi)`. -/
def seatsDown (F : Frame) (i : ℕ) : ℕ → Seat → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, m =>
    cond (never F i (hiW F i m)) [] ((loW F i m, hiW F i m) :: seatsDown F i n (down m))

/-- The seats of vertex `i` from the one above the top down to the last that can reach
`a₀`. -/
def seats (F : Frame) (i : ℕ) : List (ℕ × ℕ) := seatsDown F i 64 (up (top F i))

/-- Within `n` seats down from `m` there is one that never reaches `a₀`, and the ends of the
seats before it are exact (no subtraction is cut off at zero) and below `2³⁰`. -/
def seatsOK (F : Frame) (i : ℕ) : ℕ → Seat → Bool
  | 0, _ => false
  | n + 1, m =>
    never F i (hiW F i m) ||
      Nat.ble (loSub F i m) (loAdd F i m) && Nat.ble (hiSub F i m) (hiAdd F i m) &&
        Nat.blt (hiW F i m) 1073741824 && Nat.blt (loW F i m) 1073741824 &&
        seatsOK F i n (down m)

/-- The components raised by `d/2`. -/
def raise (h : ℕ) (comps : List (ℕ × ℕ × List ℕ)) : List (ℕ × ℕ × List ℕ) :=
  comps.map fun c => (Nat.add c.1 h, Nat.add c.2.1 h, c.2.2)

/-- Lanes `x₀, x₁, …` of 32 bits packed into one number, `x₀` in the lowest lane. -/
def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add x (Nat.shiftLeft (pack xs) 32)

/-- The packed constants of a list of segments. -/
structure Lanes where
  /-- `1` in every lane. -/
  ones : ℕ
  /-- `2³¹` in every lane. -/
  guard : ℕ
  /-- `u + 1` in the lane of the segment `(u, w)`. -/
  starts : ℕ
  /-- `w` in the lane of the segment `(u, w)`. -/
  ends : ℕ

/-- The segments of `(0, a₁)` between the cuts. -/
def Lanes.of (cuts : List ℕ) (a1 : ℕ) : Lanes :=
  ⟨pack ((cuts ++ [a1]).map fun _ => 1), Nat.shiftLeft (pack ((cuts ++ [a1]).map fun _ => 1)) 31,
    pack ((0 :: cuts).map Nat.succ), pack (cuts ++ [a1])⟩

/-- In each lane, `2³¹ - 1` where the lane of `a` is at least that of `b` and `0` elsewhere,
for lanes below `2³¹` and the guard `g` of the lanes. -/
def geM (g a b : ℕ) : ℕ :=
  Nat.sub (Nat.land (Nat.sub (Nat.add a g) b) g)
    (Nat.shiftRight (Nat.land (Nat.sub (Nat.add a g) b) g) 31)

/-- The larger lane of `a` and `b` in each lane, for lanes below `2³¹`. -/
def pmax (g a b : ℕ) : ℕ := Nat.xor b (Nat.land (Nat.xor a b) (geM g a b))

/-- The lanes of the segments `(u, w)` with `a < b + w`. -/
def before (Z : Lanes) (a b : ℕ) : ℕ := geM Z.guard Z.ends (Nat.mul (Nat.succ (Nat.sub a b)) Z.ones)

/-- The lanes of the segments `(u, w)` with `b + u < a`. -/
def after (Z : Lanes) (a b : ℕ) : ℕ := geM Z.guard (Nat.mul (Nat.sub a b) Z.ones) Z.starts

/-- The lanes of the segments in which, at some time `t`, the raised range
`[lo + t, hi + t]` (for an even vertex) or `[lo - t, hi - t]` (for an odd one) meets the
raised range `[x, y]`. -/
def meets (Z : Lanes) (even : Bool) (lo hi x y : ℕ) : ℕ :=
  cond even (Nat.land (before Z x hi) (after Z y lo)) (Nat.land (after Z hi x) (before Z lo y))

/-- The lanes in which the raised seat `[lo, hi]` meets a raised component. -/
def permits (Z : Lanes) (even : Bool) (lo hi : ℕ) : List (ℕ × ℕ × List ℕ) → ℕ
  | [] => 0
  | c :: cs => Nat.lor (meets Z even lo hi c.1 c.2.1) (permits Z even lo hi cs)

/-- The longest run of permitted seats that ends at a seat straddling the raised `σ`, lane
by lane, scanning increasing seats with the current run and the best so far. -/
def runs (Z : Lanes) (even : Bool) (s : ℕ) (comps : List (ℕ × ℕ × List ℕ)) :
    List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | p :: q :: rest, run, best =>
    runs Z even s comps (q :: rest) (Nat.land (Nat.add run Z.ones) (permits Z even p.1 p.2 comps))
      (pmax Z.guard best
        (Nat.land (Nat.land (Nat.add run Z.ones) (permits Z even p.1 p.2 comps))
          (meets Z even p.1 q.2 s s)))
  | _, _, best => best

/-- The seats that vertex `i` can hold on each segment, with raised components. -/
def caps (Z : Lanes) (F : Frame) (comps : List (ℕ × ℕ × List ℕ)) (i : ℕ) : ℕ :=
  runs Z (isEven i) (Nat.add F.s F.half) comps (seats F i).reverse 0 0

/-- The state of the dynamic program after an odd vertex, in each lane: the best total for
each class `0`, `1` or at least `2` of the last count and of the count two before. -/
structure Od where
  /-- Classes `0, 0`. -/
  o00 : ℕ
  /-- Classes `0, 1`. -/
  o01 : ℕ
  /-- Classes `0, 2`. -/
  o02 : ℕ
  /-- Classes `1, 0`. -/
  o10 : ℕ
  /-- Classes `1, 1`. -/
  o11 : ℕ
  /-- Classes `1, 2`. -/
  o12 : ℕ
  /-- Classes `2, 0`. -/
  o20 : ℕ
  /-- Classes `2, 1`. -/
  o21 : ℕ
  /-- Classes `2, 2`. -/
  o22 : ℕ

/-- The state after an even vertex, in each lane: the best total for a zero or positive last
count, with the class of the count before. -/
structure Ev where
  /-- Last count zero, class `0` before. -/
  e00 : ℕ
  /-- Last count zero, class `1` before. -/
  e01 : ℕ
  /-- Last count zero, class `2` before. -/
  e02 : ℕ
  /-- Last count positive, zero before. -/
  e10 : ℕ

/-- The state before any vertex. -/
def Od.zero : Od := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The best total of a state. -/
def Od.best (g : ℕ) (o : Od) : ℕ :=
  pmax g o.o00 (pmax g o.o01 (pmax g o.o02 (pmax g o.o10 (pmax g o.o11 (pmax g o.o12
    (pmax g o.o20 (pmax g o.o21 o.o22)))))))

/-- An even vertex with caps `c`: a positive count needs a zero count before, and at most
one when the count three before is positive. -/
def evenStep (Z : Lanes) (c : ℕ) (o : Od) : Ev :=
  ⟨pmax Z.guard o.o00 (pmax Z.guard o.o01 o.o02), pmax Z.guard o.o10 (pmax Z.guard o.o11 o.o12),
    pmax Z.guard o.o20 (pmax Z.guard o.o21 o.o22),
    Nat.land (pmax Z.guard (Nat.add o.o00 c) (Nat.add o.o01 Z.ones)) (geM Z.guard c Z.ones)⟩

/-- An odd vertex with caps `c`: a positive count needs a zero count before. -/
def oddStep (Z : Lanes) (c : ℕ) (e : Ev) : Od :=
  ⟨pmax Z.guard e.e00 e.e10, e.e01, e.e02,
    Nat.land (Nat.add e.e00 Z.ones) (geM Z.guard c Z.ones),
    Nat.land (Nat.add e.e01 Z.ones) (geM Z.guard c Z.ones),
    Nat.land (Nat.add e.e02 Z.ones) (geM Z.guard c Z.ones),
    Nat.land (Nat.add e.e00 c) (geM Z.guard c (Nat.add Z.ones Z.ones)),
    Nat.land (Nat.add e.e01 c) (geM Z.guard c (Nat.add Z.ones Z.ones)),
    Nat.land (Nat.add e.e02 c) (geM Z.guard c (Nat.add Z.ones Z.ones))⟩

/-- The state after `n` more pairs of vertices from pair `j`, with raised components. -/
def sweep (Z : Lanes) (F : Frame) (comps : List (ℕ × ℕ × List ℕ)) : ℕ → ℕ → Od → Od
  | _, 0, o => o
  | j, n + 1, o =>
    sweep Z F comps (j + 1) n (oddStep Z (caps Z F comps (2 * j + 1))
      (evenStep Z (caps Z F comps (2 * j)) o))

/-- The integral `∑ z (w - u)` of the step function whose value on the segment of lane `j`
ending at `w` is lane `j` of `b`, over the segments from `u`. -/
def total (b : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | u, j, w :: ws =>
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight b (Nat.mul j 32)) 4294967295) (Nat.sub w u))
      (total b w (Nat.succ j) ws)
  | _, _, [] => 0

/-- The list increases strictly. -/
def increasing : List ℕ → Bool
  | a :: b :: rest => Nat.blt a b && increasing (b :: rest)
  | _ => true

end Kernel

open Kernel in
/-- The test of one certificate:

* `d` is positive and below `2²⁹`, and the frame has `σ d` and `d/2`;
* `0 < a₀ < a₁ < 1` and `b₀ ≤ b₁`;
* the pair rule has the shape of the dynamic program: `2σ - a₀ + b₁ < 1` and
  `2σ - 2a₀ + 2b₁ < 1`;
* the number of vertices is even and below `2²⁰`;
* the cuts increase in `(0, a₁)`;
* the components lie in `[0, 1]` and cover the host;
* the seats of every vertex are exact, below `2³⁰`, and fewer than 64;
* the integral of the dynamic program's step function is below `N/10`. -/
def certOK (c : Cert) : Bool :=
  Nat.blt 0 c.d && Nat.blt c.d 536870912 && decide ((c.frame.s : ℚ) = cutoff * c.d) &&
    Nat.beq (Nat.add c.frame.half c.frame.half) c.d && Nat.blt 0 c.frame.a0 &&
    Nat.blt c.frame.a0 c.frame.a1 && Nat.blt c.frame.a1 c.d && Nat.ble c.frame.b0 c.frame.b1 &&
    Nat.blt (Nat.add (Nat.add c.frame.s c.frame.s) c.frame.b1) (Nat.add c.d c.frame.a0) &&
    Nat.blt (Nat.add (Nat.add c.frame.s c.frame.s) (Nat.add c.frame.b1 c.frame.b1))
      (Nat.add c.d (Nat.add c.frame.a0 c.frame.a0)) &&
    Nat.beq (Nat.mod c.n 2) 0 && Nat.blt c.n 1048576 &&
    increasing (0 :: (c.cuts ++ [c.frame.a1])) &&
    c.comps.all (fun x => Nat.ble x.2.1 c.d) && hostOK (c.frame.box c.d) c.d c.comps &&
    (List.range c.n).all (fun i => seatsOK c.frame i 64 (up (top c.frame i))) &&
    Nat.blt
      (Nat.mul 10 (total ((sweep (Lanes.of c.cuts c.frame.a1) c.frame
          (raise c.frame.half c.comps) 0 (Nat.div c.n 2) Od.zero).best
            (Lanes.of c.cuts c.frame.a1).guard) 0 0 (c.cuts ++ [c.frame.a1])))
      (Nat.mul c.n c.d)

/-- The test of the leaf at the end of `path` from root cell `k`: the certificate's frame
is the leaf box, and the certificate passes. -/
def leafOK (k : ℕ) (path : List Dir) (c : Cert) : Bool :=
  decide ((rootBox k).descend path = c.frame.box c.d) && certOK c

/-- Root cell `k` passes: the paths of its leaves form a split tree of depth at most 12, and
every leaf has a certificate that passes. -/
def RootOK (k : ℕ) : Prop :=
  ∃ ps : List (List Dir), complete 12 ps = true ∧ ∀ p ∈ ps, ∃ c, leafOK k p c = true

/-- Root cell `k` passes if the paths of a list of passing leaves form a split tree. -/
theorem rootOK_of_leaves {k : ℕ} (ls : List {p // ∃ c, leafOK k p c = true})
    (h : complete 12 (ls.map Subtype.val) = true) : RootOK k :=
  ⟨ls.map Subtype.val, h, by
    simp only [List.mem_map]
    rintro _ ⟨l, -, rfl⟩
    exact l.2⟩

end Erdos361.Certificates.Wedge
