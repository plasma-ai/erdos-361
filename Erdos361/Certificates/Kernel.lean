module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Kernel-form nonnegative rational arithmetic

A `NQ` is a nonnegative rational number `num / (denPred + 1)`, not necessarily in lowest
terms, whose denominator is positive by construction. Its operations apply `Nat.add`,
`Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.ble` and `Nat.blt` directly, so the kernel runs them on
literals in `decide +kernel` without unfolding the instances behind `+`, `-`, `*`, `/`, `≤`
and `<`. Each operation is proved equal to the operation it replaces on `ℚ`, through
`NQ.val`; subtraction is truncated at zero.
-/

@[expose] public section

namespace Erdos361.Certificates

/-- The nonnegative rational number `num / (denPred + 1)`, not necessarily in lowest terms. -/
structure NQ where
  /-- The numerator. -/
  num : ℕ
  /-- The denominator minus one. -/
  denPred : ℕ

namespace NQ

/-- The denominator, which is positive. -/
def den (q : NQ) : ℕ := Nat.succ q.denPred

/-- The value. -/
def val (q : NQ) : ℚ := q.num / q.den

/-- The natural number `n`. -/
def ofNat (n : ℕ) : NQ := ⟨n, 0⟩

/-- The fraction `n / d`, for a positive `d`. -/
def ofFrac (n d : ℕ) : NQ := ⟨n, Nat.sub d 1⟩

/-- The sum. -/
def add (a b : NQ) : NQ :=
  ⟨Nat.add (Nat.mul a.num b.den) (Nat.mul b.num a.den), Nat.sub (Nat.mul a.den b.den) 1⟩

/-- The difference truncated at zero. -/
def tsub (a b : NQ) : NQ :=
  ⟨Nat.sub (Nat.mul a.num b.den) (Nat.mul b.num a.den), Nat.sub (Nat.mul a.den b.den) 1⟩

/-- The product. -/
def mul (a b : NQ) : NQ := ⟨Nat.mul a.num b.num, Nat.sub (Nat.mul a.den b.den) 1⟩

/-- The product with a natural number. -/
def nsmul (n : ℕ) (a : NQ) : NQ := ⟨Nat.mul n a.num, a.denPred⟩

/-- The quotient by a natural number; division by zero gives zero, as in `ℚ`. -/
def divNat (a : NQ) : ℕ → NQ
  | 0 => ⟨0, 0⟩
  | n + 1 => ⟨a.num, Nat.sub (Nat.mul a.den (Nat.succ n)) 1⟩

/-- The quotient; division by zero gives zero, as in `ℚ`. -/
def div (a b : NQ) : NQ :=
  match b.num with
  | 0 => ⟨0, 0⟩
  | k + 1 => ⟨Nat.mul a.num b.den, Nat.sub (Nat.mul (Nat.succ k) a.den) 1⟩

/-- `decide (a.val ≤ b.val)` by cross multiplication. -/
def le (a b : NQ) : Bool := Nat.ble (Nat.mul a.num b.den) (Nat.mul b.num a.den)

/-- `decide (a.val < b.val)` by cross multiplication. -/
def lt (a b : NQ) : Bool := Nat.blt (Nat.mul a.num b.den) (Nat.mul b.num a.den)

/-- The minimum. -/
def min (a b : NQ) : NQ := cond (le a b) a b

/-- The maximum. -/
def max (a b : NQ) : NQ := cond (le a b) b a

/-- The floor. -/
def floorNat (a : NQ) : ℕ := Nat.div a.num a.den

/-- The denominator is positive. -/
theorem den_pos (q : NQ) : 0 < q.den := Nat.succ_pos _

/-- The denominator is nonzero in `ℚ`. -/
theorem den_ne_zero (q : NQ) : (q.den : ℚ) ≠ 0 := by
  exact_mod_cast (den_pos q).ne'

/-- The value is nonnegative. -/
theorem val_nonneg (q : NQ) : 0 ≤ q.val := by
  unfold val
  positivity

/-- `Nat.succ (Nat.sub m 1) = m` for positive `m`. -/
theorem succ_sub_one {m : ℕ} (hm : 0 < m) : Nat.succ (Nat.sub m 1) = m :=
  Nat.succ_pred_eq_of_pos hm

/-- The denominator of a sum, difference or product. -/
theorem den_prod (a b : NQ) : Nat.succ (Nat.sub (Nat.mul a.den b.den) 1) = a.den * b.den :=
  succ_sub_one (Nat.mul_pos (den_pos a) (den_pos b))

/-- The denominator of `add`. -/
theorem den_add (a b : NQ) : (add a b).den = a.den * b.den := den_prod a b

/-- The denominator of `tsub`. -/
theorem den_tsub (a b : NQ) : (tsub a b).den = a.den * b.den := den_prod a b

/-- The denominator of `mul`. -/
theorem den_mul (a b : NQ) : (mul a b).den = a.den * b.den := den_prod a b

/-- The value of `ofNat`. -/
theorem val_ofNat (n : ℕ) : (ofNat n).val = n := by
  simp [ofNat, val, den]

/-- The value of `ofFrac` with a positive denominator. -/
theorem val_ofFrac (n : ℕ) {d : ℕ} (hd : 0 < d) : (ofFrac n d).val = n / d := by
  rw [val, show (ofFrac n d).den = d from succ_sub_one hd]
  rfl

/-- `add` adds values. -/
theorem val_add (a b : NQ) : (add a b).val = a.val + b.val := by
  have ha := den_ne_zero a
  have hb := den_ne_zero b
  rw [val, den_add, val, val]
  simp only [add, Nat.add_eq, Nat.mul_eq]
  push_cast
  field_simp

/-- `tsub` subtracts values, truncated at zero. -/
theorem val_tsub (a b : NQ) : (tsub a b).val = Max.max (a.val - b.val) 0 := by
  have ha : (0 : ℚ) < a.den := by exact_mod_cast den_pos a
  have hb : (0 : ℚ) < b.den := by exact_mod_cast den_pos b
  have hab : (0 : ℚ) < a.den * b.den := mul_pos ha hb
  rw [val, den_tsub, val, val, div_sub_div _ _ ha.ne' hb.ne']
  simp only [tsub, Nat.sub_eq, Nat.mul_eq]
  rcases le_total (b.num * a.den) (a.num * b.den) with h | h
  · have h' : (b.num : ℚ) * a.den ≤ a.num * b.den := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_left (div_nonneg (by linarith) hab.le)]
    push_cast
    ring
  · have h' : (a.num : ℚ) * b.den ≤ b.num * a.den := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hab.le)]
    simp

/-- `mul` multiplies values. -/
theorem val_mul (a b : NQ) : (mul a b).val = a.val * b.val := by
  have ha := den_ne_zero a
  have hb := den_ne_zero b
  rw [val, den_mul, val, val]
  simp only [mul, Nat.mul_eq]
  push_cast
  field_simp

/-- `nsmul` multiplies the value by a natural number. -/
theorem val_nsmul (n : ℕ) (a : NQ) : (nsmul n a).val = n * a.val := by
  simp only [nsmul, val, den, Nat.mul_eq]
  push_cast
  ring

/-- `divNat` divides the value by a natural number. -/
theorem val_divNat (a : NQ) (n : ℕ) : (divNat a n).val = a.val / n := by
  rcases n with _ | n
  · simp [divNat, val]
  · have ha := den_ne_zero a
    have hd : (divNat a (n + 1)).den = a.den * (n + 1) :=
      succ_sub_one (Nat.mul_pos (den_pos a) (Nat.succ_pos n))
    rw [val, hd, val]
    simp only [divNat]
    push_cast
    field_simp

/-- `div` divides values. -/
theorem val_div (a b : NQ) : (div a b).val = a.val / b.val := by
  have ha := den_ne_zero a
  have hb := den_ne_zero b
  rcases b with ⟨_ | k, d⟩
  · simp [div, val]
  · have hd : (div a ⟨k + 1, d⟩).den = (k + 1) * a.den :=
      succ_sub_one (Nat.mul_pos (Nat.succ_pos k) (den_pos a))
    rw [val, hd, val, val]
    simp only [div, Nat.mul_eq] at *
    push_cast
    field_simp

/-- `le` decides `≤` on values. -/
theorem le_iff (a b : NQ) : le a b = true ↔ a.val ≤ b.val := by
  have ha : (0 : ℚ) < a.den := by exact_mod_cast den_pos a
  have hb : (0 : ℚ) < b.den := by exact_mod_cast den_pos b
  rw [le, Nat.ble_eq, val, val, div_le_div_iff₀ ha hb, Nat.mul_eq, Nat.mul_eq]
  exact_mod_cast Iff.rfl

/-- `lt` decides `<` on values. -/
theorem lt_iff (a b : NQ) : lt a b = true ↔ a.val < b.val := by
  have ha : (0 : ℚ) < a.den := by exact_mod_cast den_pos a
  have hb : (0 : ℚ) < b.den := by exact_mod_cast den_pos b
  rw [lt, Nat.blt_eq, val, val, div_lt_div_iff₀ ha hb, Nat.mul_eq, Nat.mul_eq]
  exact_mod_cast Iff.rfl

/-- `le` is `decide` of `≤` on values. -/
theorem le_eq (a b : NQ) : le a b = decide (a.val ≤ b.val) := by
  rw [Bool.eq_iff_iff, le_iff, decide_eq_true_iff]

/-- `min` takes the minimum of values. -/
theorem val_min (a b : NQ) : (min a b).val = Min.min a.val b.val := by
  rw [min, le_eq]
  by_cases h : a.val ≤ b.val
  · simp [h]
  · simp [h, le_of_lt (lt_of_not_ge h)]

/-- `max` takes the maximum of values. -/
theorem val_max (a b : NQ) : (max a b).val = Max.max a.val b.val := by
  rw [max, le_eq]
  by_cases h : a.val ≤ b.val
  · simp [h]
  · simp [h, le_of_lt (lt_of_not_ge h)]

/-- `floorNat` is the floor of the value. -/
theorem floorNat_eq (a : NQ) : floorNat a = ⌊a.val⌋₊ := by
  rw [floorNat, val, Nat.floor_div_eq_div]
  rfl

end NQ

/-- A rational number `pos - neg` in kernel form, as the difference of two nonnegative
rationals. Its operations reduce to those of `NQ`, without normalization. -/
structure SQ where
  /-- The part added. -/
  pos : NQ
  /-- The part subtracted. -/
  neg : NQ

namespace SQ

/-- The value. -/
def val (q : SQ) : ℚ := q.pos.val - q.neg.val

/-- A nonnegative rational number. -/
def ofNQ (q : NQ) : SQ := ⟨q, NQ.ofNat 0⟩

/-- The natural number `n`. -/
def ofNat (n : ℕ) : SQ := ofNQ (NQ.ofNat n)

/-- The sum. -/
def add (a b : SQ) : SQ := ⟨NQ.add a.pos b.pos, NQ.add a.neg b.neg⟩

/-- The negation. -/
def negate (a : SQ) : SQ := ⟨a.neg, a.pos⟩

/-- The difference. -/
def sub (a b : SQ) : SQ := add a (negate b)

/-- The product. -/
def mul (a b : SQ) : SQ :=
  ⟨NQ.add (NQ.mul a.pos b.pos) (NQ.mul a.neg b.neg),
    NQ.add (NQ.mul a.pos b.neg) (NQ.mul a.neg b.pos)⟩

/-- The product with a natural number. -/
def nsmul (n : ℕ) (a : SQ) : SQ := ⟨NQ.nsmul n a.pos, NQ.nsmul n a.neg⟩

/-- The quotient by a natural number; division by zero gives zero, as in `ℚ`. -/
def divNat (a : SQ) (n : ℕ) : SQ := ⟨NQ.divNat a.pos n, NQ.divNat a.neg n⟩

/-- `decide (a.val ≤ b.val)`. -/
def le (a b : SQ) : Bool := NQ.le (NQ.add a.pos b.neg) (NQ.add b.pos a.neg)

/-- `decide (a.val < b.val)`. -/
def lt (a b : SQ) : Bool := NQ.lt (NQ.add a.pos b.neg) (NQ.add b.pos a.neg)

/-- The positive part `max a 0`. -/
def max0 (a : SQ) : SQ := cond (NQ.le a.neg a.pos) a (ofNat 0)

/-- The value of `ofNQ`. -/
theorem val_ofNQ (q : NQ) : (ofNQ q).val = q.val := by
  simp [ofNQ, val, NQ.val_ofNat]

/-- The value of `ofNat`. -/
theorem val_ofNat (n : ℕ) : (ofNat n).val = n := by
  rw [ofNat, val_ofNQ, NQ.val_ofNat]

/-- `add` adds values. -/
theorem val_add (a b : SQ) : (add a b).val = a.val + b.val := by
  simp only [add, val, NQ.val_add]
  ring

/-- `negate` negates the value. -/
theorem val_negate (a : SQ) : (negate a).val = -a.val := by
  simp only [negate, val]
  ring

/-- `sub` subtracts values. -/
theorem val_sub (a b : SQ) : (sub a b).val = a.val - b.val := by
  rw [sub, val_add, val_negate]
  ring

/-- `mul` multiplies values. -/
theorem val_mul (a b : SQ) : (mul a b).val = a.val * b.val := by
  simp only [mul, val, NQ.val_add, NQ.val_mul]
  ring

/-- `nsmul` multiplies the value by a natural number. -/
theorem val_nsmul (n : ℕ) (a : SQ) : (nsmul n a).val = n * a.val := by
  simp only [nsmul, val, NQ.val_nsmul]
  ring

/-- `divNat` divides the value by a natural number. -/
theorem val_divNat (a : SQ) (n : ℕ) : (divNat a n).val = a.val / n := by
  simp only [divNat, val, NQ.val_divNat]
  ring

/-- `le` decides `≤` on values. -/
theorem le_iff (a b : SQ) : le a b = true ↔ a.val ≤ b.val := by
  rw [le, NQ.le_iff, NQ.val_add, NQ.val_add, val, val]
  constructor <;> intro h <;> linarith

/-- `lt` decides `<` on values. -/
theorem lt_iff (a b : SQ) : lt a b = true ↔ a.val < b.val := by
  rw [lt, NQ.lt_iff, NQ.val_add, NQ.val_add, val, val]
  constructor <;> intro h <;> linarith

/-- `max0` takes the positive part. -/
theorem val_max0 (a : SQ) : (max0 a).val = Max.max a.val 0 := by
  rw [max0]
  cases h : NQ.le a.neg a.pos
  · have h' : a.pos.val < a.neg.val := lt_of_not_ge fun h'' =>
      Bool.false_ne_true (h ▸ (NQ.le_iff _ _).mpr h'')
    rw [Bool.cond_false, val_ofNat, Nat.cast_zero, max_eq_right (by rw [val]; linarith)]
  · have h' := (NQ.le_iff _ _).mp h
    rw [Bool.cond_true, max_eq_left (by rw [val]; linarith)]

end SQ

/-- `cond` on `Nat.beq` is an `if` on equality. -/
theorem cond_beq {α : Type*} (t i : ℕ) (a b : α) :
    cond (Nat.beq t i) a b = if t = i then a else b := by
  cases h : Nat.beq t i
  · simp [Nat.ne_of_beq_eq_false h]
  · simp [Nat.eq_of_beq_eq_true h]

/-- The kernel's `Nat.mod` is `%`. -/
theorem nat_mod (m n : ℕ) : Nat.mod m n = m % n := rfl

/-- The kernel's `Nat.div` is `/`. -/
theorem nat_div (m n : ℕ) : Nat.div m n = m / n := rfl

/-- The kernel's `Nat.lor` is `|||`. -/
theorem nat_lor (m n : ℕ) : Nat.lor m n = m ||| n := rfl

/-- The kernel's `Nat.xor` is `^^^`. -/
theorem nat_xor (m n : ℕ) : Nat.xor m n = m ^^^ n := rfl

/-- The kernel's `Nat.shiftLeft` is `<<<`. -/
theorem nat_shiftLeft (m n : ℕ) : Nat.shiftLeft m n = m <<< n := rfl

/-- The kernel's `Nat.shiftRight` is `>>>`. -/
theorem nat_shiftRight (m n : ℕ) : Nat.shiftRight m n = m >>> n := rfl

end Erdos361.Certificates
