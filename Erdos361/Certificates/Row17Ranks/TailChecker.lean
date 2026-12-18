module

public import Erdos361.Certificates.Kernel

/-! # Exact gates for the Row 17 analytic rank tail -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- Check the four small-divisor repeat breakpoints and their analytic joins.
The joined estimate is `1/(2*h) + 1/21`. -/
def repeatOK (h : ℕ) (q : NQ) : Bool :=
  Nat.blt 0 h && NQ.le ((NQ.ofFrac 1 (Nat.mul 2 h)).add (NQ.ofFrac 1 21)) q &&
    (List.range' 2 20).all fun d =>
      Nat.beq (Nat.mod d 2) 0 || Nat.beq (Nat.mod 60 d) 0 ||
        let k := Nat.div (Nat.sub (Nat.add (Nat.div (Nat.sub d 1) 2) h) 1) h
        Nat.ble (Nat.mul k q.den) (Nat.mul d q.num)

/-- The integrated rank charge through `2/9`, written as three slope increments. -/
def peakCharge : NQ :=
  (NQ.ofFrac 65 9072).add ((NQ.ofFrac 1 810).add (NQ.ofFrac 13 11880))

/-- Check the large-order score at `x=2/9` without any signed rational arithmetic. -/
def peakOK (s cap : NQ) : Bool :=
  NQ.le ((s.divNat 501).add ((NQ.ofFrac 22 63).mul s))
    (cap.add (peakCharge.add ((NQ.ofFrac 8 63).mul (NQ.ofFrac 13 48))))

end Erdos361.Certificates.Row17Ranks
