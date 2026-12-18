module

public import Erdos361.UpperBound.Rows.Row0.Window.WindowCharge

/-!
# Integer tests for pure windows at the fourth join

All lengths are in units of one nine-millionth. The two affine
costs of a longer word are checked at both scale endpoints.
-/

@[expose] public section

namespace Erdos361.Reciprocal

def fourthPairTest (i h r B x : ℕ) : Bool :=
  Nat.ble ((h + 1) * 2100000 + h * r * x)
    (9000000 + h * B + (h + 1) * (i + 1) * x)

def fourthForceTest (i H r B f x : ℕ) : Bool :=
  Nat.ble (H * (4200000 + 2 * r * x))
    (18000000 + H * (2 * B + (2 * (i + 1) + f) * x))

def fourthWordTest (lo hi i h B e r f : ℕ) : Bool :=
  let H := (e - 2) / (r - 1) + 1
  (Nat.beq f 1 && Nat.ble ((2 * r - 1) * hi) (2 * B)) ||
    (Nat.blt e (r + h * (r - 1)) && Nat.ble 1 h && Nat.ble ((r - 1) * hi) B &&
      fourthPairTest i h r B lo && fourthPairTest i h r B hi) ||
    (Nat.blt 1 r && Nat.blt h H && Nat.ble H (2 * h) &&
      Nat.ble ((2 * r - 1 - f) * hi) (2 * B) &&
      fourthForceTest i H r B f lo && fourthForceTest i H r B f hi)

def fourthOrderCheck (lo hi i h b e : ℕ) : Bool :=
  let r := e / h + 1
  let B := e * b
  Nat.ble (r * hi) B || Nat.blt e (h * (r - 1) + 2) ||
    (Nat.beq (h % 2) 0 && Nat.blt (e + e % 2) (h * (r - 1) + 4)) ||
    Nat.beq (60060 % e) 0 || Nat.ble (r * 2100000) (B + r * (i + 1) * lo) ||
    fourthWordTest lo hi i h B e r (if Row0.windowCharge h e then 1 else 0)

end Erdos361.Reciprocal
