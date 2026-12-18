module

public import Erdos361.Certificates.T4Generator.Checker
public import Erdos361.Certificates.T4Exclusion.Search

/-! # Checker for the high-rate block rows of the row 19 ledger runs

A high-rate block row caps the total of `w` consecutive windows, the window of length `w a`
at the cutoff `t`, by `ρ = p/d` of that length, using `h` copies of the window. Kneser in the
stabilizer quotient bounds the rank `k` of the projected window at an order `e ∤ 420` by
`highRankCap h e`, and a rate above `ρ` needs `k ≥ ⌊p e/d⌋ + 1`. So only finitely many orders
are possible, and at each the support `A ∋ 0` of the projected window has exactly that rank,
its `h`-fold sumset misses the target class `b`, and its fibers miss less than
`δ = k - p e/d < 1/4` of one fiber in all, so any two of them miss less than `2 δ`.

The search lists every such support. For each label `r` a witness `(m, j)` puts `b - j r` in
the `m`-fold sumset, whose labels have tails from `π₂ + (m - 2) π₁`, where
`π₂ ≥ 2 t - (2 - 2 δ) Y` bounds the tails of the pairs and `π₁ ≥ t - Y/2` the cost of each
label of `A`. The least member of `r` through the run's cutoff `C` is then at least
`(1 - π₂ - (m - 2) π₁)/j`, and the label masses give `e P(C) ≤ highWidth`, which the checker
puts at most `e B`. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.T4Generator

open T4Receivers (maskSet mem_maskSet maskSet_or maskSet_oneBit)
open T4Exclusion (maskSum maskSet_maskSum)

/-- The rank cap of `h` copies of one window at order `e` for an even target: Kneser gives
`h (k - 1) + 2 ≤ e`, and at even `h` the half-word reflection adds `f = 1` at odd `e` and
`f = 2` at even `e`. -/
def highRankCap (h e : ℕ) : ℕ :=
  if h % 2 = 1 then 1 + (e - 2) / h else 1 + (e - 2 - (if e % 2 = 1 then 1 else 2)) / h

/-- The least rank above `p e / d`. -/
def highSize (p d e : ℕ) : ℕ := p * e / d + 1

/-- The orders below this bound are the only ones where a rank above `p e / d` meets
`h (k - 1) + 2 ≤ e`, once `d < h p`. -/
def highOrderBound (h p d : ℕ) : ℕ := d * (h - 2) / (h * p - d)

/-- The mask of the `m`-fold sumset of a support mask. -/
def maskNsmul (e a : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => maskSum e (maskNsmul e a m) a

/-- The increasing completions of a support mask by `left` labels from `next` on whose `h`-fold
sumset misses the target `b`. -/
def highSearch (e b h : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, a => [a]
  | left + 1, next, a =>
    (List.range' next (e - next)).flatMap fun r =>
      if (maskNsmul e (Nat.lor a (2 ^ r)) h).testBit b then []
      else highSearch e b h left (r + 1) (Nat.lor a (2 ^ r))

/-- A saturated support, with witnesses `(m, j)` for each label `r < e`: the label `b - j r`
lies in the `m`-fold sumset. -/
structure HighSupport where
  /-- The support mask. -/
  mask : ℕ
  /-- The witnesses of each label. -/
  wit : List (List (ℕ × ℕ))

/-- Every witness has `2 ≤ m < h`, `1 ≤ j` and `b - j r` in the `m`-fold sumset. -/
def witnessOK (e b h : ℕ) (s : HighSupport) : Bool :=
  (List.range e).all fun r => (s.wit.getD r []).all fun w =>
    Nat.ble 2 w.1 && Nat.blt w.1 h && Nat.ble 1 w.2 &&
      (maskNsmul e s.mask w.1).testBit ((b + w.2 * (e - r)) % e)

/-- The listed supports at the order `e` and the target class `b`. -/
def highSupports (cases : List (ℕ × ℕ × List HighSupport)) (e b : ℕ) : List HighSupport :=
  (cases.filter fun c => c.1 == e && c.2.1 == b).flatMap fun c => c.2.2

/-- One order and target class: the rank cap is below the least rank above `p e / d`, or it
equals that rank, and every support of the search comes with a deficit `δ < 1/4` and is listed
with valid witnesses. -/
def highCaseOK (h p d e b : ℕ) (sups : List HighSupport) : Bool :=
  Nat.blt (highRankCap h e) (highSize p d e) ||
    (highRankCap h e == highSize p d e &&
      (highSearch e b h (highSize p d e - 1) 1 1).all (fun m =>
        Nat.blt (4 * (highSize p d e * d - p * e)) d && sups.any fun s => s.mask == m) &&
      sups.all (witnessOK e b h))

/-- A target class `b` at the order `e` is zero, is not a multiple of `gcd e 420`, or passes
`highCaseOK`. -/
def highClassOK (h p d : ℕ) (cases : List (ℕ × ℕ × List HighSupport)) (e b : ℕ) : Bool :=
  b == 0 || b % Nat.gcd e 420 != 0 || highCaseOK h p d e b (highSupports cases e b)

/-- An order `e` is zero, divides `420`, or has every target class passing `highClassOK`. -/
def highOrderOK (h p d : ℕ) (cases : List (ℕ × ℕ × List HighSupport)) (e : ℕ) : Bool :=
  e == 0 || 420 % e == 0 || (List.range e).all (highClassOK h p d cases e)

/-- Every order up to the bound passes `highOrderOK`, and `h ≥ 3` with `d < h p`. -/
def highOrdersOK (h p d : ℕ) (cases : List (ℕ × ℕ × List HighSupport)) : Bool :=
  Nat.ble 3 h && Nat.blt d (h * p) &&
    (List.range (highOrderBound h p d + 1)).all (highOrderOK h p d cases)

/-- Two checked pieces of a range check the whole range. -/
theorem all_range'_append {f : ℕ → Bool} {s m n : ℕ} (h₁ : (List.range' s m).all f = true)
    (h₂ : (List.range' (s + m) n).all f = true) : (List.range' s (m + n)).all f = true := by
  rw [← List.range'_append_1, List.all_append, h₁, h₂, Bool.and_self]

/-- A checked point is a checked range of length one. -/
theorem all_range'_one {f : ℕ → Bool} {s : ℕ} (h : f s = true) :
    (List.range' s 1).all f = true := by
  simp [h]

/-- An order whose target classes all pass passes. -/
theorem highOrderOK_of_classes {h p d e : ℕ} {cases : List (ℕ × ℕ × List HighSupport)}
    (hcls : (List.range' 0 e).all (highClassOK h p d cases e) = true) :
    highOrderOK h p d cases e = true := by
  rw [highOrderOK, List.range_eq_range', hcls, Bool.or_true]

/-- The parameters of a high-rate row: the run's cutoff `C` and benchmark `B`, an upper bound
on the window's cutoff `t`, and a lower bound on its length `Y`. -/
structure HighTuple where
  /-- The run's cutoff `C`. -/
  cutoff : NQ
  /-- The run's benchmark `B`. -/
  bench : NQ
  /-- The window's cutoff `t`. -/
  top : NQ
  /-- The window's length `Y`. -/
  scale : NQ

/-- The pair tail start `π₂ = (2 t - (2 - 2 δ) Y)₊` with `δ = k - p e/d`. -/
def highPair (p d e : ℕ) (tp : HighTuple) : NQ :=
  NQ.tsub (NQ.nsmul 2 tp.top)
    (NQ.mul ⟨2 * d - 2 * (highSize p d e * d - p * e), d - 1⟩ tp.scale)

/-- The label cost bound `π₁ = (t - Y/2)₊`. -/
def highSingle (tp : HighTuple) : NQ := NQ.tsub tp.top (NQ.divNat tp.scale 2)

/-- The least-member bound of one label: the largest `(1 - π₂ - (m - 2) π₁)₊ / j` over its
witnesses. -/
def highLeast (p d e : ℕ) (tp : HighTuple) (ws : List (ℕ × ℕ)) : NQ :=
  ws.foldr (fun w l => NQ.max l (NQ.divNat (NQ.tsub (NQ.ofNat 1)
    (NQ.add (highPair p d e tp) (NQ.nsmul (w.1 - 2) (highSingle tp)))) w.2)) (NQ.ofNat 0)

/-- The label bound `∑_{r < e} (C - L_r)₊` of a support. -/
def highWidth (p d e : ℕ) (s : HighSupport) (tp : HighTuple) : NQ :=
  (List.range e).foldr (fun r acc =>
    NQ.add (NQ.tsub tp.cutoff (highLeast p d e tp (s.wit.getD r []))) acc) (NQ.ofNat 0)

/-- Every listed support at every order has label bound at most `e B`. -/
def highTupleOK (p d : ℕ) (cases : List (ℕ × ℕ × List HighSupport)) (tp : HighTuple) : Bool :=
  cases.all fun c => c.2.2.all fun s => NQ.le (highWidth p d c.1 s tp) (NQ.nsmul c.1 tp.bench)

/-! ### Soundness of the masks and the search -/

section Sound

variable {e : ℕ} [NeZero e]

/-- The mask of the `m`-fold sumset is the `m`-fold sumset of the mask. -/
theorem maskSet_maskNsmul (a : ℕ) : ∀ m : ℕ, maskSet e (maskNsmul e a m) = m • maskSet e a
  | 0 => by
    rw [maskNsmul, zero_nsmul, show (1 : ℕ) = 2 ^ 0 from rfl,
      maskSet_oneBit (NeZero.pos e), Nat.cast_zero, Finset.singleton_zero]
  | m + 1 => by rw [maskNsmul, maskSet_maskSum, maskSet_maskNsmul a m, succ_nsmul]

/-- A label below `e` lies in the mask exactly when its bit is set. -/
theorem testBit_iff_mem {a r : ℕ} (hr : r < e) :
    a.testBit r = true ↔ (r : ZMod e) ∈ maskSet e a := by
  rw [mem_maskSet, ZMod.val_natCast, Nat.mod_eq_of_lt hr]

/-- Every completion by an increasing list whose `h`-fold sumset misses `b` is found. -/
theorem highSearch_complete {b h : ℕ} (hb : b < e) {C X : Finset (ZMod e)} {a : ℕ}
    (xs : List ℕ) (next : ℕ) (hX : maskSet e a = X) (horder : xs.Pairwise (· < ·))
    (hmem : ∀ r ∈ xs, next ≤ r ∧ r < e)
    (hcover : C = X ∪ xs.toFinset.image (Nat.cast : ℕ → ZMod e))
    (hmiss : (b : ZMod e) ∉ h • C) :
    ∃ mask ∈ highSearch e b h xs.length next a, maskSet e mask = C := by
  classical
  induction xs generalizing next a X with
  | nil => exact ⟨a, by simp [highSearch], by simpa [hcover] using hX⟩
  | cons r xs ih =>
    rw [List.pairwise_cons] at horder
    obtain ⟨hr, hre⟩ := hmem r (by simp)
    have hrest (x : ℕ) (hx : x ∈ xs) : r + 1 ≤ x ∧ x < e :=
      ⟨horder.1 _ hx, (hmem x (by simp [hx])).2⟩
    have hcover' : C = insert (r : ZMod e) X ∪ xs.toFinset.image (Nat.cast : ℕ → ZMod e) := by
      rw [hcover, List.toFinset_cons, Finset.image_insert, Finset.union_insert,
        Finset.insert_union]
    have hX' : maskSet e (Nat.lor a (2 ^ r)) = insert (r : ZMod e) X := by
      change maskSet e (a ||| 2 ^ r) = _
      rw [maskSet_or, hX, maskSet_oneBit hre, Finset.union_singleton]
    have hsub : insert (r : ZMod e) X ⊆ C := hcover' ▸ Finset.subset_union_left
    have hkeep : (maskNsmul e (Nat.lor a (2 ^ r)) h).testBit b = false := by
      rw [Bool.eq_false_iff, ne_eq, testBit_iff_mem hb, maskSet_maskNsmul, hX']
      exact fun hm => hmiss (Finset.nsmul_subset_nsmul_left hsub hm)
    obtain ⟨mask, hm, hmask⟩ := ih (r + 1) hX' horder.2 hrest hcover'
    refine ⟨mask, ?_, hmask⟩
    simp only [List.length_cons, highSearch, List.mem_flatMap]
    refine ⟨r, List.mem_range'_1.mpr ⟨hr, by omega⟩, ?_⟩
    simpa only [hkeep, Bool.false_eq_true, ite_false] using hm

/-- A support `C ∋ 0` of `k + 1` labels whose `h`-fold sumset misses `b` is found by the search
from `{0}`. -/
theorem highSearch_root {b h k : ℕ} (hb : b < e) {C : Finset (ZMod e)} (hzero : 0 ∈ C)
    (hcard : C.card = k + 1) (hmiss : (b : ZMod e) ∉ h • C) :
    ∃ mask ∈ highSearch e b h k 1 1, maskSet e mask = C := by
  classical
  let xs := (List.range e).filter fun r : ℕ => decide ((r : ZMod e) ∈ C.erase 0)
  have hxs (r : ℕ) : r ∈ xs ↔ r < e ∧ (r : ZMod e) ∈ C.erase 0 := by simp [xs]
  have himage : xs.toFinset.image (Nat.cast : ℕ → ZMod e) = C.erase 0 := by
    ext r
    constructor
    · intro hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact ((hxs i).mp (List.mem_toFinset.mp hi)).2
    · intro hr
      refine Finset.mem_image.mpr ⟨r.val, List.mem_toFinset.mpr ((hxs _).mpr ⟨ZMod.val_lt r, ?_⟩),
        ZMod.natCast_zmod_val r⟩
      simpa only [ZMod.natCast_zmod_val] using hr
  have hlen : xs.length = k := by
    have hnd : xs.Nodup := (List.nodup_range (n := e)).filter _
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod e) xs.toFinset := by
      intro r hr q hq heq
      have hr' := ((hxs r).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hr))).1
      have hq' := ((hxs q).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hq))).1
      have h := congrArg ZMod.val heq
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hq'] using h
    have := Finset.card_image_of_injOn hinj
    rw [himage, Finset.card_erase_of_mem hzero, hcard, List.toFinset_card_of_nodup hnd] at this
    omega
  have horder : xs.Pairwise (· < ·) := List.pairwise_lt_range.sublist List.filter_sublist
  have hmem (r : ℕ) (hr : r ∈ xs) : 1 ≤ r ∧ r < e := by
    obtain ⟨hre, hrC⟩ := (hxs r).mp hr
    refine ⟨Nat.pos_of_ne_zero ?_, hre⟩
    rintro rfl
    exact (Finset.mem_erase.mp hrC).1 (by simp)
  have hX : maskSet e 1 = ({0} : Finset (ZMod e)) := by
    simpa using maskSet_oneBit (e := e) (NeZero.pos e)
  have hcover : C = {0} ∪ xs.toFinset.image (Nat.cast : ℕ → ZMod e) := by
    rw [himage, Finset.singleton_union, Finset.insert_erase hzero]
  simpa only [hlen] using highSearch_complete hb xs 1 hX horder hmem hcover hmiss

end Sound

end Erdos361.Certificates.T4Generator
