module

public import Erdos361.Certificates.T4Generator.SplitsSound
import Mathlib.Tactic.Linarith

/-! # Kernel checker for the donor leaves of the row 19 branch trees

A donor leaf closes a cell tree on a prefix of `m` windows through the translated Lev donor.
If the windows total more than the benchmark `B`, a dual over the context with
the row `∑_{q ≥ m} z_q ≤ p` shows that the windows from `m` carry more than the floor `p`. The
short donor below `v - m a` then has a Lev block: a difference step `d`, a Lev parameter `k`,
the residue `x` of the least member modulo `d`, the class `c` of the target and the scale `b`
of its top member, with `lo + d k p ≤ b ≤ v - m lo`. The checker runs over every such branch
with `d k p ≤ v - (m + 1) lo` and bisects the scale `b`. A box closes in one of two ways.

* **Straddle.** An `h`-fold block of the target's class has its ends below and above `1`.
* **Holes.** For each class `r`, a member of class `r` with `g` copies reflected into an
  `h`-fold block of the class `c - g r` would put the target in the submonoid, which leaves a
  hole of class `r`. Outside the holes each class has density at most `1/d`, which caps the
  windows from `start` to `stop` (`capSum`); a dual over the context and these caps closes
  the box.

`DonorFacts` collects what the profile supplies for one branch, and `donorLeafOK_sound` turns
a checked leaf into the bound on the total. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The bisection tree of a donor branch over the scale of the donor top. -/
inductive DonorBox where
  /-- A Lev block of the target's class straddles `1`. -/
  | straddle
  /-- A dual over the context and the caps of the listed windows, with the holes of each
  class as `(g, h)` pairs. -/
  | dual (caps : List (ℕ × ℕ)) (dual : List (ℕ × NQ)) (holes : List (List (ℕ × ℕ)))
  /-- The two halves of the box. -/
  | split (left right : DonorBox)

/-- The data of one donor leaf: the floor and its dual, a bound on the difference step and
the Lev parameter, and the box trees of the branches `(d, k, x, c)` that a straddle does not
close outright. -/
structure DonorLeaf where
  /-- The floor `p`. -/
  floor : NQ
  /-- The dual over the context and the floor row. -/
  floorDual : List (ℕ × NQ)
  /-- A bound on `d` and `k`. -/
  steps : ℕ
  /-- The box trees, by branch. -/
  boxes : List ((ℕ × ℕ × ℕ × ℕ) × DonorBox)

/-- A donor branch: the scale cell, difference step, Lev parameter, residue of the least
member, class of the target and floor. -/
structure Branch where
  /-- The least minimum scale. -/
  lo : NQ
  /-- The greatest minimum scale. -/
  hi : NQ
  /-- The difference step. -/
  d : ℕ
  /-- The Lev parameter. -/
  k : ℕ
  /-- The residue of the least member. -/
  x : ℕ
  /-- The class of the target. -/
  c : ℕ
  /-- The floor. -/
  p : NQ

/-- The Lev fee `d k (k + 1) p`. -/
def levFee (β : Branch) : NQ := NQ.nsmul (β.d * β.k * (β.k + 1)) β.p

/-- At least the lower end of the `h`-fold Lev block over a box with top scale at most `b1`. -/
def levLow (β : Branch) (b1 : NQ) (h : ℕ) : NQ :=
  NQ.tsub (NQ.add (NQ.nsmul (h - 2 * β.k) β.hi) (NQ.nsmul (2 * β.k) b1)) (levFee β)

/-- At most the upper end of the `h`-fold Lev block over a box with top scale at least `b0`. -/
def levHigh (β : Branch) (b0 : NQ) (h : ℕ) : NQ :=
  NQ.add (NQ.add (NQ.nsmul (h - 2 * β.k) b0) (NQ.nsmul (2 * β.k) β.lo)) (levFee β)

/-- Some Lev block of the target's class straddles `1` throughout the box. -/
def straddleOK (β : Branch) (b0 b1 : NQ) : Bool :=
  (List.range (NQ.floorNat (NQ.div (NQ.ofNat 1) β.lo) + 1)).any fun h =>
    Nat.ble (2 * β.k) h && Nat.beq (h * β.x % β.d) β.c &&
      NQ.lt (levLow β b1 h) (NQ.ofNat 1) && NQ.lt (NQ.ofNat 1) (levHigh β b0 h)

/-- The lower end of the hole that `g` copies reflect into the `h`-fold block. -/
def holeLo (β : Branch) (b0 : NQ) (g h : ℕ) : NQ :=
  NQ.divNat (NQ.tsub (NQ.ofNat 1) (levHigh β b0 h)) g

/-- The upper end of the hole that `g` copies reflect into the `h`-fold block. -/
def holeHi (β : Branch) (b1 : NQ) (g h : ℕ) : NQ :=
  NQ.divNat (NQ.tsub (NQ.ofNat 1) (levLow β b1 h)) g

/-- The pair `(g, h)` gives a nonempty hole of class `r`: the block lies in the class
`c - g r`. -/
def holeOK (β : Branch) (b0 b1 : NQ) (r : ℕ) (gh : ℕ × ℕ) : Bool :=
  Nat.ble 1 gh.1 && Nat.ble (2 * β.k) gh.2 && Nat.beq ((gh.2 * β.x + gh.1 * r) % β.d) β.c &&
    NQ.lt (holeLo β b0 gh.1 gh.2) (holeHi β b1 gh.1 gh.2)

/-- `1/d` of the part of `[L, U]` outside the listed holes, scanned in order. -/
def classCap (d : ℕ) : NQ → NQ → List (NQ × NQ) → NQ
  | L, U, [] => NQ.divNat (NQ.tsub U L) d
  | L, U, (α, β) :: rest =>
    cond (NQ.lt L β && NQ.lt α U)
      (NQ.add (NQ.divNat (NQ.tsub (NQ.max α L) L) d) (classCap d (NQ.min β U) U rest))
      (classCap d L U rest)

/-- The holes of class `r`. -/
def classHoles (β : Branch) (b0 b1 : NQ) (holes : List (List (ℕ × ℕ))) (r : ℕ) :
    List (NQ × NQ) :=
  (holes.getD r []).map fun gh => (holeLo β b0 gh.1 gh.2, holeHi β b1 gh.1 gh.2)

/-- The caps of the classes below `n` on `[L, U]`. -/
def capSum (β : Branch) (b0 b1 : NQ) (holes : List (List (ℕ × ℕ))) (L U : NQ) : ℕ → NQ
  | 0 => NQ.ofNat 0
  | n + 1 => NQ.add (capSum β b0 b1 holes L U n) (classCap β.d L U (classHoles β b0 b1 holes n))

/-- The least scale of the windows before `stop`, over the cell. -/
def capLow (V lo hi : NQ) (stop : ℕ) : NQ := NQ.max lo (NQ.tsub V (NQ.nsmul stop hi))

/-- The greatest scale of the windows from `start`, over the cell. -/
def capHigh (V lo : NQ) (start : ℕ) : NQ := NQ.tsub V (NQ.nsmul start lo)

/-- The windows from `start` to `stop` total at most `rhs`. -/
def blockRow (start stop : ℕ) (rhs : NQ) : Row :=
  ⟨List.replicate start 0 ++ List.replicate (stop - start) 1, [], rhs⟩

/-- The cap row of the windows from `s.1` to `s.2`. -/
def capRow (V : NQ) (β : Branch) (b0 b1 : NQ) (holes : List (List (ℕ × ℕ))) (s : ℕ × ℕ) :
    Row :=
  blockRow s.1 s.2 (capSum β b0 b1 holes (capLow V β.lo β.hi s.2) (capHigh V β.lo s.1) β.d)

/-- A box tree closes its branch on the top scales `[b0, b1]`. -/
def boxOK (V B : NQ) (size : ℕ) (ctx : List Row) (β : Branch) : NQ → NQ → DonorBox → Bool
  | b0, b1, .straddle => straddleOK β b0 b1
  | b0, b1, .dual caps dual holes =>
    (List.range β.d).all (fun r => (holes.getD r []).all (holeOK β b0 b1 r)) &&
      caps.all (fun s => Nat.blt s.1 s.2 && Nat.ble s.2 size &&
        NQ.le (capLow V β.lo β.hi s.2) (capHigh V β.lo s.1)) &&
      leafOK size B (ctx ++ caps.map (capRow V β b0 b1 holes)) dual
  | b0, b1, .split left right =>
    boxOK V B size ctx β b0 (NQ.divNat (NQ.add b0 b1) 2) left &&
      boxOK V B size ctx β (NQ.divNat (NQ.add b0 b1) 2) b1 right

/-- The box tree of a branch, a straddle by default. -/
def findBox (key : ℕ × ℕ × ℕ × ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × DonorBox) → DonorBox
  | [] => .straddle
  | e :: rest => if e.1 = key then e.2 else findBox key rest

/-- A donor leaf on the prefix of `m` windows: a positive floor with its dual, a bound on the
branches, and a closed box tree for every branch. -/
def donorLeafOK (V B lo hi : NQ) (size m : ℕ) (ctx : List Row) (l : DonorLeaf) : Bool :=
  NQ.lt (NQ.ofNat 0) l.floor &&
    leafOK size B (ctx ++ [blockRow m size l.floor]) l.floorDual &&
    NQ.lt (NQ.tsub V (NQ.nsmul (m + 1) lo)) (NQ.nsmul (l.steps + 1) l.floor) &&
    (List.range (l.steps + 1)).all fun d => (List.range (l.steps + 1)).all fun k =>
      !(Nat.ble 1 d && Nat.ble 1 k &&
          NQ.le (NQ.add lo (NQ.nsmul (d * k) l.floor)) (NQ.tsub V (NQ.nsmul m lo))) ||
        (List.range d).all fun x => (List.range d).all fun c =>
          !Nat.beq (c % Nat.gcd 420 d) 0 ||
            boxOK V B size ctx ⟨lo, hi, d, k, x, c, l.floor⟩ (NQ.add lo (NQ.nsmul (d * k) l.floor))
              (NQ.tsub V (NQ.nsmul m lo)) (findBox (d, k, x, c) l.boxes)

mutual
  /-- Check the donor leaves of a tree in order, returning the unused data. -/
  def Tree.donorsOK (V B lo hi : NQ) (size : ℕ) :
      List Row → Tree → List DonorLeaf → Option (List DonorLeaf)
    | _, .leaf _, ds => some ds
    | _, .receiver _, [] => none
    | ctx, .receiver m, l :: ds => cond (donorLeafOK V B lo hi size m ctx l) (some ds) none
    | ctx, .split word rhs child options, ds =>
      (Tree.donorsOK V B lo hi size (ctx ++ [wordRow word rhs]) child ds).bind
        (Branches.donorsOK V B lo hi size ctx options)
  /-- Check the donor leaves of the option branches in order. -/
  def Branches.donorsOK (V B lo hi : NQ) (size : ℕ) :
      List Row → Branches → List DonorLeaf → Option (List DonorLeaf)
    | _, .nil, ds => some ds
    | ctx, .cons caps child rest, ds =>
      (Tree.donorsOK V B lo hi size (ctx ++ capRows caps) child ds).bind
        (Branches.donorsOK V B lo hi size ctx rest)
end

/-- The donor leaves of the cells, one list per cell. -/
def cellsDonorsOK (V B : NQ) : List Cell → List (List DonorLeaf) → Bool
  | [], [] => true
  | c :: cs, ds :: dss =>
    (Tree.donorsOK V B c.lo c.hi c.size c.rows c.tree ds).isSome && cellsDonorsOK V B cs dss
  | _, _ => false

/-- The donor leaves of a run. -/
def runDonorsOK (r : Run) (dss : List (List DonorLeaf)) : Bool :=
  cellsDonorsOK r.cutoff r.benchmark r.cells dss

/-- What the profile supplies for one donor branch `(d, k, x, c)` of a leaf on `m` windows:
a scale `a` in the cell, a donor mass above the floor, the scale `b` of the donor top, the
profile `P` as a sum of class profiles `Q r`, the Lev blocks (`straddle`), the holes they
leave (`hole`), the density of each class (`density`) and the windows (`window`). -/
structure DonorFacts (V lo hi : NQ) (size m : ℕ) (p : NQ) (z : ℕ → ℝ) (d k x c : ℕ) where
  /-- The minimum scale. -/
  a : ℝ
  /-- The scale of the donor top. -/
  b : ℝ
  /-- The donor mass. -/
  mass : ℝ
  /-- The profile. -/
  P : ℝ → ℝ
  /-- The class profiles. -/
  Q : ℕ → ℝ → ℝ
  lo_le : (lo.val : ℝ) ≤ a
  le_hi : a ≤ hi.val
  floor_lt : (p.val : ℝ) < mass
  one_le_d : 1 ≤ d
  one_le_k : 1 ≤ k
  x_lt : x < d
  c_lt : c < d
  c_mod : c % Nat.gcd 420 d = 0
  lower : (lo.val : ℝ) + d * k * p.val ≤ b
  upper : b ≤ (V.val : ℝ) - m * lo.val
  straddle : ∀ h, 2 * k ≤ h → h * x % d = c →
    1 ≤ ((h - 2 * k : ℕ) : ℝ) * a + 2 * k * b - d * k * (k + 1) * mass ∨
      2 * k * a + ((h - 2 * k : ℕ) : ℝ) * b + d * k * (k + 1) * mass ≤ 1
  hole : ∀ r g h, r < d → 1 ≤ g → 2 * k ≤ h → (h * x + g * r) % d = c → ∀ α β : ℝ, 0 ≤ α →
    (1 - (2 * k * a + ((h - 2 * k : ℕ) : ℝ) * b + d * k * (k + 1) * mass)) / g ≤ α → α ≤ β →
    g * β ≤ 1 → β ≤ (1 - (((h - 2 * k : ℕ) : ℝ) * a + 2 * k * b - d * k * (k + 1) * mass)) / g →
    Q r β = Q r α
  density : ∀ r α β, r < d → 0 ≤ α → α ≤ β → Q r β - Q r α ≤ (β - α) / d
  sum : ∀ y, 0 ≤ y → P y = ∑ r ∈ Finset.range d, Q r y
  window : ∀ start stop, start < stop → stop ≤ size →
    ∑ q ∈ Finset.Ico start stop, z q ≤ P (capHigh V lo start).val - P (capLow V lo hi stop).val

/-- The minimum commutes with taking real values. -/
theorem cast_min (a b : NQ) : ((NQ.min a b).val : ℝ) = min (a.val : ℝ) (b.val : ℝ) := by
  rw [NQ.val_min, Rat.cast_min]

/-- Truncated subtraction in real values. -/
theorem cast_tsub (a b : NQ) : ((NQ.tsub a b).val : ℝ) = max ((a.val : ℝ) - b.val) 0 := by
  rw [NQ.val_tsub]
  push_cast
  rfl

/-- Division by a natural number in real values. -/
theorem cast_divNat (a : NQ) (n : ℕ) : ((NQ.divNat a n).val : ℝ) = a.val / n := by
  rw [NQ.val_divNat]
  push_cast
  rfl

/-- Multiples in real values. -/
theorem cast_nsmul (n : ℕ) (a : NQ) : ((NQ.nsmul n a).val : ℝ) = n * a.val := by
  rw [NQ.val_nsmul]
  push_cast
  rfl

/-- Sums in real values. -/
theorem cast_add (a b : NQ) : ((NQ.add a b).val : ℝ) = a.val + b.val := by
  rw [NQ.val_add]
  push_cast
  rfl

/-- A strict kernel comparison also holds between the real values. -/
theorem cast_lt {a b : NQ} (h : NQ.lt a b = true) : (a.val : ℝ) < b.val := by
  exact_mod_cast (NQ.lt_iff a b).mp h

/-- The coefficients of a block row. -/
theorem blockRow_coeff (start stop q : ℕ) (v : NQ) :
    (blockRow start stop v).coeff q = if start ≤ q ∧ q < stop then 1 else 0 := by
  unfold Row.coeff blockRow
  simp only [List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none, Nat.cast_zero,
    sub_zero]
  rcases lt_or_ge q start with hq | hq
  · rw [List.getElem?_append_left (by simpa using hq)]
    simp [hq, show ¬ start ≤ q by omega]
  · rw [List.getElem?_append_right (by simpa using hq)]
    simp only [List.length_replicate, List.getElem?_replicate]
    by_cases hs : q < stop
    · simp [show q - start < stop - start by omega, hq, hs]
    · simp [show ¬ q - start < stop - start by omega, hs]

/-- A block row reads off the windows from `start` to `stop`. -/
theorem sum_blockRow {size start stop : ℕ} (hstop : stop ≤ size) (v : NQ) (z : ℕ → ℝ) :
    ∑ q ∈ Finset.range size, (blockRow start stop v).coeff q * z q =
      ∑ q ∈ Finset.Ico start stop, z q := by
  simp_rw [blockRow_coeff, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- **Class caps.** A function of density at most `1/d` that is constant across each listed
hole rises by at most `classCap` over `[L, U]`. -/
theorem classCap_sound {d : ℕ} (hd : 0 < d) {F : ℝ → ℝ}
    (hdens : ∀ α β : ℝ, 0 ≤ α → α ≤ β → F β - F α ≤ (β - α) / d) :
    ∀ (holes : List (NQ × NQ)), (∀ e ∈ holes, (e.1.val : ℝ) < e.2.val ∧
      ∀ α β : ℝ, 0 ≤ α → (e.1.val : ℝ) ≤ α → α ≤ β → β ≤ e.2.val → F β = F α) →
    ∀ L U : NQ, (L.val : ℝ) ≤ U.val → F U.val - F L.val ≤ (classCap d L U holes).val
  | [], _, L, U, hLU => by
    rw [classCap, cast_divNat, cast_tsub, max_eq_left (by linarith)]
    exact hdens _ _ (by exact_mod_cast NQ.val_nonneg L) hLU
  | (α, β) :: rest, hholes, L, U, hLU => by
    have hrest := classCap_sound hd hdens rest fun e he => hholes e (List.mem_cons_of_mem _ he)
    obtain ⟨hαβ, hconst⟩ := hholes (α, β) List.mem_cons_self
    unfold classCap
    cases hc : (NQ.lt L β && NQ.lt α U)
    · exact hrest L U hLU
    · simp only [Bool.and_eq_true] at hc
      have hLβ := cast_lt hc.1
      have hαU := cast_lt hc.2
      simp only [Bool.cond_true]
      rw [cast_add, cast_divNat, cast_tsub, cast_max]
      have hL0 : (0 : ℝ) ≤ L.val := by exact_mod_cast NQ.val_nonneg L
      have hM : max (α.val : ℝ) L.val ≤ ((NQ.min β U).val : ℝ) := by
        rw [cast_min]
        exact max_le (le_min hαβ.le hαU.le) (le_min hLβ.le hLU)
      have hMU : ((NQ.min β U).val : ℝ) ≤ U.val := by rw [cast_min]; exact min_le_right _ _
      have h₁ := hdens L.val (max (α.val : ℝ) L.val) hL0 (le_max_right _ _)
      have h₂ := hconst (max (α.val : ℝ) L.val) ((NQ.min β U).val : ℝ)
        (hL0.trans (le_max_right _ _)) (le_max_left _ _) hM (by rw [cast_min]; exact min_le_left _ _)
      have h₃ := hrest (NQ.min β U) U hMU
      rw [max_eq_left (by linarith [le_max_right (α.val : ℝ) L.val])]
      linarith

variable {V B lo hi : NQ} {size m : ℕ} {p : NQ} {z : ℕ → ℝ} {d k x c : ℕ}

/-- The Lev block's lower end is at most `levLow` throughout the box. -/
theorem lowEnd_le (f : DonorFacts V lo hi size m p z d k x c) {b1 : NQ} (hb : f.b ≤ b1.val)
    (h : ℕ) : ((h - 2 * k : ℕ) : ℝ) * f.a + 2 * k * f.b - d * k * (k + 1) * f.mass ≤
      (levLow ⟨lo, hi, d, k, x, c, p⟩ b1 h).val := by
  rw [levLow, levFee, cast_tsub, cast_add, cast_nsmul, cast_nsmul, cast_nsmul]
  refine le_max_of_le_left ?_
  have h₁ := mul_le_mul_of_nonneg_left f.le_hi (Nat.cast_nonneg (h - 2 * k))
  have h₂ := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * k)
  have h₃ := mul_le_mul_of_nonneg_left f.floor_lt.le
    (by positivity : (0 : ℝ) ≤ d * k * (k + 1))
  push_cast
  linarith

/-- The Lev block's upper end is at least `levHigh` throughout the box. -/
theorem le_highEnd (f : DonorFacts V lo hi size m p z d k x c) {b0 : NQ} (hb : (b0.val : ℝ) ≤ f.b)
    (h : ℕ) : ((levHigh ⟨lo, hi, d, k, x, c, p⟩ b0 h).val : ℝ) ≤
      2 * k * f.a + ((h - 2 * k : ℕ) : ℝ) * f.b + d * k * (k + 1) * f.mass := by
  rw [levHigh, levFee, cast_add, cast_add, cast_nsmul, cast_nsmul, cast_nsmul]
  have h₁ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (h - 2 * k))
  have h₂ := mul_le_mul_of_nonneg_left f.lo_le (by positivity : (0 : ℝ) ≤ 2 * k)
  have h₃ := mul_le_mul_of_nonneg_left f.floor_lt.le
    (by positivity : (0 : ℝ) ≤ d * k * (k + 1))
  push_cast
  linarith

/-- A checked hole is a hole of the class profile. -/
theorem hole_of_holeOK (f : DonorFacts V lo hi size m p z d k x c) {b0 b1 : NQ}
    (hb0 : (b0.val : ℝ) ≤ f.b) (hb1 : f.b ≤ b1.val) {r : ℕ} (hr : r < d) {gh : ℕ × ℕ}
    (h : holeOK ⟨lo, hi, d, k, x, c, p⟩ b0 b1 r gh = true) :
    ((holeLo ⟨lo, hi, d, k, x, c, p⟩ b0 gh.1 gh.2).val : ℝ) <
        (holeHi ⟨lo, hi, d, k, x, c, p⟩ b1 gh.1 gh.2).val ∧
      ∀ α β : ℝ, 0 ≤ α → ((holeLo ⟨lo, hi, d, k, x, c, p⟩ b0 gh.1 gh.2).val : ℝ) ≤ α → α ≤ β →
        β ≤ (holeHi ⟨lo, hi, d, k, x, c, p⟩ b1 gh.1 gh.2).val → f.Q r β = f.Q r α := by
  simp only [holeOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hg, hk⟩, hcls⟩, hlt⟩ := h
  have hlt' := cast_lt hlt
  have hg' : (0 : ℝ) < gh.1 := by exact_mod_cast hg
  refine ⟨hlt', fun α β hα hlo hαβ hhi => f.hole r gh.1 gh.2 hr hg hk hcls α β hα ?_ hαβ ?_ ?_⟩
  · refine le_trans ?_ hlo
    rw [holeLo, cast_divNat, cast_tsub, NQ.val_ofNat, Nat.cast_one, Rat.cast_one]
    exact div_le_div_of_nonneg_right (le_max_of_le_left (by linarith [le_highEnd f hb0 gh.2]))
      hg'.le
  · have hlow : (0 : ℝ) ≤ (levLow ⟨lo, hi, d, k, x, c, p⟩ b1 gh.2).val := by
      exact_mod_cast NQ.val_nonneg _
    have hle : ((holeHi ⟨lo, hi, d, k, x, c, p⟩ b1 gh.1 gh.2).val : ℝ) ≤ 1 / gh.1 := by
      rw [holeHi, cast_divNat, cast_tsub, NQ.val_ofNat, Nat.cast_one, Rat.cast_one]
      exact div_le_div_of_nonneg_right (max_le (by linarith) zero_le_one) hg'.le
    calc (gh.1 : ℝ) * β ≤ gh.1 * (1 / gh.1) := mul_le_mul_of_nonneg_left (hhi.trans hle) hg'.le
      _ = 1 := by field_simp
  · refine hhi.trans ?_
    have hpos : (0 : ℝ) < ((holeHi ⟨lo, hi, d, k, x, c, p⟩ b1 gh.1 gh.2).val : ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast NQ.val_nonneg _) hlt'
    rw [holeHi, cast_divNat, cast_tsub, NQ.val_ofNat, Nat.cast_one, Rat.cast_one] at hpos ⊢
    have hle : ((levLow ⟨lo, hi, d, k, x, c, p⟩ b1 gh.2).val : ℝ) < 1 := by
      by_contra hcon
      rw [max_eq_right (by linarith), zero_div] at hpos
      exact lt_irrefl 0 hpos
    rw [max_eq_left (by linarith)]
    exact div_le_div_of_nonneg_right (by linarith [lowEnd_le f hb1 gh.2]) hg'.le

/-- The caps of the classes below `n` bound their rise over `[L, U]`. -/
theorem capSum_sound (f : DonorFacts V lo hi size m p z d k x c) {b0 b1 : NQ}
    (hb0 : (b0.val : ℝ) ≤ f.b) (hb1 : f.b ≤ b1.val) {holes : List (List (ℕ × ℕ))}
    (hholes : ∀ r < d, (holes.getD r []).all (holeOK ⟨lo, hi, d, k, x, c, p⟩ b0 b1 r) = true)
    {L U : NQ} (hLU : (L.val : ℝ) ≤ U.val) :
    ∀ n ≤ d, ∑ r ∈ Finset.range n, (f.Q r U.val - f.Q r L.val) ≤
      (capSum ⟨lo, hi, d, k, x, c, p⟩ b0 b1 holes L U n).val
  | 0, _ => by simp [capSum, NQ.val_ofNat]
  | n + 1, hn => by
    rw [Finset.sum_range_succ, capSum, cast_add]
    have ih := capSum_sound f hb0 hb1 hholes hLU n (by omega)
    have hd : 0 < d := by omega
    have hcls := classCap_sound (d := d) hd (F := f.Q n)
      (fun α β hα hαβ => f.density n α β (by omega) hα hαβ)
      (classHoles ⟨lo, hi, d, k, x, c, p⟩ b0 b1 holes n) (fun e he => by
        simp only [classHoles, List.mem_map] at he
        obtain ⟨gh, hgh, rfl⟩ := he
        have hall := hholes n (by omega)
        rw [List.all_eq_true] at hall
        exact hole_of_holeOK f hb0 hb1 (by omega) (hall gh hgh)) L U hLU
    linarith

/-- The cap rows of a checked box hold. -/
theorem capRow_holds (f : DonorFacts V lo hi size m p z d k x c) {b0 b1 : NQ}
    (hb0 : (b0.val : ℝ) ≤ f.b) (hb1 : f.b ≤ b1.val) {holes : List (List (ℕ × ℕ))}
    (hholes : ∀ r < d, (holes.getD r []).all (holeOK ⟨lo, hi, d, k, x, c, p⟩ b0 b1 r) = true)
    {s : ℕ × ℕ} (hs : s.1 < s.2) (hsize : s.2 ≤ size)
    (hLU : NQ.le (capLow V lo hi s.2) (capHigh V lo s.1) = true) :
    (capRow V ⟨lo, hi, d, k, x, c, p⟩ b0 b1 holes s).Holds size z := by
  unfold Row.Holds capRow
  rw [sum_blockRow hsize]
  have hLU' := cast_le hLU
  have hsum := capSum_sound f hb0 hb1 hholes hLU' d le_rfl
  rw [Finset.sum_sub_distrib, ← f.sum _ (by exact_mod_cast NQ.val_nonneg _),
    ← f.sum _ (by exact_mod_cast NQ.val_nonneg _)] at hsum
  exact (f.window s.1 s.2 hs hsize).trans hsum

/-- **Boxes.** A checked box tree containing the donor top leaves no masses above the
benchmark. -/
theorem boxOK_sound (f : DonorFacts V lo hi size m p z d k x c) {ctx : List Row}
    (hz : ∀ q, 0 ≤ z q) (hctx : ∀ r ∈ ctx, r.Holds size z)
    (hbig : (B.val : ℝ) < ∑ q ∈ Finset.range size, z q) :
    ∀ (t : DonorBox) (b0 b1 : NQ), boxOK V B size ctx ⟨lo, hi, d, k, x, c, p⟩ b0 b1 t = true →
      (b0.val : ℝ) ≤ f.b → f.b ≤ b1.val → False
  | .straddle, b0, b1, h, hb0, hb1 => by
    simp only [boxOK, straddleOK, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
      Nat.beq_eq] at h
    obtain ⟨h, -, ⟨⟨hk, hcls⟩, hlow⟩, hhigh⟩ := h
    have hlow' := cast_lt hlow
    have hhigh' := cast_lt hhigh
    rw [NQ.val_ofNat, Nat.cast_one, Rat.cast_one] at hlow' hhigh'
    rcases f.straddle h hk hcls with h₁ | h₁
    · linarith [lowEnd_le f hb1 h]
    · linarith [le_highEnd f hb0 h]
  | .dual caps dual holes, b0, b1, h, hb0, hb1 => by
    simp only [boxOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.blt_eq,
      Nat.ble_eq] at h
    obtain ⟨⟨hholes, hcaps⟩, hleaf⟩ := h
    have hholes' : ∀ r < d,
        (holes.getD r []).all (holeOK ⟨lo, hi, d, k, x, c, p⟩ b0 b1 r) = true :=
      fun r hr => List.all_eq_true.mpr (hholes r hr)
    have hsum := leafOK_sound hleaf hz (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact hctx r hr
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hcaps s hs
        exact capRow_holds f hb0 hb1 hholes' h₁ h₂ h₃)
    linarith
  | .split left right, b0, b1, h, hb0, hb1 => by
    simp only [boxOK, Bool.and_eq_true] at h
    rcases le_total f.b ((NQ.divNat (NQ.add b0 b1) 2).val : ℝ) with hmid | hmid
    · exact boxOK_sound f hz hctx hbig left b0 _ h.1 hb0 hmid
    · exact boxOK_sound f hz hctx hbig right _ b1 h.2 hmid hb1

/-- The box tree that `findBox` returns is among the listed ones or a straddle. -/
theorem findBox_spec (key : ℕ × ℕ × ℕ × ℕ) :
    ∀ boxes : List ((ℕ × ℕ × ℕ × ℕ) × DonorBox),
      findBox key boxes = .straddle ∨ ∃ e ∈ boxes, findBox key boxes = e.2
  | [] => Or.inl rfl
  | e :: rest => by
    unfold findBox
    split_ifs
    · exact Or.inr ⟨e, List.mem_cons_self, rfl⟩
    · rcases findBox_spec key rest with h | ⟨e', he', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h⟩

/-- **Donor leaves.** A checked donor leaf bounds the total of nonnegative masses satisfying
its context, once every floor that the windows from `m` exceed gives the facts of a branch. -/
theorem donorLeafOK_sound {ctx : List Row} {l : DonorLeaf}
    (h : donorLeafOK V B lo hi size m ctx l = true) (hz : ∀ q, 0 ≤ z q)
    (hctx : ∀ r ∈ ctx, r.Holds size z)
    (hfacts : (l.floor.val : ℝ) < ∑ q ∈ Finset.Ico m size, z q →
      ∃ d k x c, Nonempty (DonorFacts V lo hi size m l.floor z d k x c)) :
    ∑ q ∈ Finset.range size, z q ≤ B.val := by
  by_contra hbig
  rw [not_le] at hbig
  simp only [donorLeafOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hp, hfloor⟩, hsteps⟩, hall⟩ := h
  have hmass : (l.floor.val : ℝ) < ∑ q ∈ Finset.Ico m size, z q := by
    by_contra hle
    rw [not_lt] at hle
    have := leafOK_sound hfloor hz (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact hctx r hr
      · rw [List.mem_singleton.mp hr]
        unfold Row.Holds
        rw [sum_blockRow le_rfl]
        exact hle)
    linarith
  obtain ⟨d, k, x, c, ⟨f⟩⟩ := hfacts hmass
  have hp' := cast_lt hp
  rw [NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero] at hp'
  have hsteps' := cast_lt hsteps
  rw [cast_tsub, cast_nsmul, cast_nsmul] at hsteps'
  replace hsteps' := lt_of_le_of_lt (le_max_left _ _) hsteps'
  have hdk : (d * k : ℕ) < l.steps + 1 := by
    have h₁ : ((d * k : ℕ) : ℝ) * l.floor.val < ((l.steps + 1 : ℕ) : ℝ) * l.floor.val := by
      push_cast at hsteps' ⊢
      linarith [f.lower, f.upper]
    exact_mod_cast lt_of_mul_lt_mul_right h₁ hp'.le
  have hd1 := f.one_le_d
  have hk1 := f.one_le_k
  have hd : d < l.steps + 1 := by nlinarith
  have hk : k < l.steps + 1 := by nlinarith
  rcases hall d hd k hk with hskip | hbox
  · have : NQ.le (NQ.add lo (NQ.nsmul (d * k) l.floor)) (NQ.tsub V (NQ.nsmul m lo)) = true := by
      rw [NQ.le_iff]
      have h₁ : ((NQ.add lo (NQ.nsmul (d * k) l.floor)).val : ℝ) ≤
          ((NQ.tsub V (NQ.nsmul m lo)).val : ℝ) := by
        rw [cast_add, cast_nsmul, cast_tsub, cast_nsmul]
        push_cast
        linarith [f.lower, f.upper, le_max_left ((V.val : ℝ) - m * lo.val) 0]
      exact_mod_cast h₁
    have e₁ : Nat.ble 1 d = true := by simpa using hd1
    have e₂ : Nat.ble 1 k = true := by simpa using hk1
    rw [e₁, e₂, this] at hskip
    exact absurd hskip (by decide)
  · have hb := hbox x f.x_lt c f.c_lt
    rcases hb with hb | hb
    · rw [f.c_mod] at hb
      exact absurd hb (by decide)
    · refine boxOK_sound f hz hctx hbig _ _ _ hb ?_ ?_
      · rw [cast_add, cast_nsmul]
        push_cast
        linarith [f.lower]
      · rw [cast_tsub, cast_nsmul]
        exact le_max_of_le_left (by linarith [f.upper])

mutual
  /-- The donor leaves of a tree whose leaves check hold their bound. -/
  theorem Tree.receivers_of_donorsOK {lo hi : NQ} (hz : ∀ q, 0 ≤ z q)
      (hfacts : ∀ m (p : NQ), (p.val : ℝ) < ∑ q ∈ Finset.Ico m size, z q →
        ∃ d k x c, Nonempty (DonorFacts V lo hi size m p z d k x c)) :
      ∀ (ctx : List Row) (t : Tree) (ds : List DonorLeaf),
        (Tree.donorsOK V B lo hi size ctx t ds).isSome = true → t.Receivers size z B.val ctx
    | _, .leaf _, _, _ => trivial
    | _, .receiver _, [], h => by simp [Tree.donorsOK] at h
    | ctx, .receiver m, l :: ds, h => by
      simp only [Tree.donorsOK] at h
      cases hl : donorLeafOK V B lo hi size m ctx l
      · simp [hl] at h
      · exact fun hctx => donorLeafOK_sound hl hz hctx (hfacts m l.floor)
    | ctx, .split word rhs child options, ds, h => by
      simp only [Tree.donorsOK] at h
      cases hc : Tree.donorsOK V B lo hi size (ctx ++ [wordRow word rhs]) child ds with
      | none => simp [hc] at h
      | some ds' =>
        rw [hc, Option.bind_some] at h
        exact ⟨Tree.receivers_of_donorsOK hz hfacts _ child ds (by simp [hc]),
          Branches.receivers_of_donorsOK hz hfacts ctx options ds' h⟩
  /-- The donor leaves of the option branches hold their bound. -/
  theorem Branches.receivers_of_donorsOK {lo hi : NQ} (hz : ∀ q, 0 ≤ z q)
      (hfacts : ∀ m (p : NQ), (p.val : ℝ) < ∑ q ∈ Finset.Ico m size, z q →
        ∃ d k x c, Nonempty (DonorFacts V lo hi size m p z d k x c)) :
      ∀ (ctx : List Row) (bs : Branches) (ds : List DonorLeaf),
        (Branches.donorsOK V B lo hi size ctx bs ds).isSome = true →
          bs.Receivers size z B.val ctx
    | _, .nil, _, _ => trivial
    | ctx, .cons caps child rest, ds, h => by
      simp only [Branches.donorsOK] at h
      cases hc : Tree.donorsOK V B lo hi size (ctx ++ capRows caps) child ds with
      | none => simp [hc] at h
      | some ds' =>
        rw [hc, Option.bind_some] at h
        exact ⟨Tree.receivers_of_donorsOK hz hfacts _ child ds (by simp [hc]),
          Branches.receivers_of_donorsOK hz hfacts ctx rest ds' h⟩
end

/-- Checked donor data gives every cell of the list a passing donor walk. -/
theorem cellsDonorsOK_sound {V B : NQ} :
    ∀ (cs : List Cell) (dss : List (List DonorLeaf)), cellsDonorsOK V B cs dss = true →
      ∀ c ∈ cs, ∃ ds, (Tree.donorsOK V B c.lo c.hi c.size c.rows c.tree ds).isSome = true
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [cellsDonorsOK] at h
  | _ :: _, [], h => by simp [cellsDonorsOK] at h
  | c :: cs, ds :: dss, h => by
    simp only [cellsDonorsOK, Bool.and_eq_true] at h
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact ⟨ds, h.1⟩
    · exact cellsDonorsOK_sound cs dss h.2 c' hc'

end Erdos361.Certificates.T4Generator
