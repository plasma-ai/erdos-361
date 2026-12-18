module

public import Erdos361.Certificates.T5bSevenfold.Checker

/-!
# Order 11 of row 21's sevenfold gates, slab by slab

Row 21's sevenfold gates on the 420 class exclude order 11, which closes only against the row
bound `R(s) = (4s - 3/5)/11` near the actual cutoff. Slab `j < 32` of `[3/10, 7/23]` is
`[3/10 + j/7360, 3/10 + (j + 1)/7360]`; its spec counts widths at the upper cutoff `c`, with
sample `c - 4 low`, against `R(3/10 + j/7360) = (1104 + j)/20240`.
-/

@[expose] public section

namespace Erdos361.Certificates.T5bSevenfold

open A15Powers

/-- Slab `j` of `[3/10, 7/23]`: cutoff `3/10 + (j + 1)/7360`, sample `cutoff - 4 low`, benchmark
`R(3/10 + j/7360)`. -/
def Spec.r84Slab (G : Spec) (j : ℕ) : Spec :=
  { G with
    cutoff := NQ.ofFrac (2209 + j) 7360
    cap := NQ.tsub (NQ.ofFrac (2209 + j) 7360) (NQ.nsmul 4 G.low)
    bench := NQ.ofFrac (1104 + j) 20240 }

/-- Order 11 closes on all 32 slabs with the listed supports. -/
def Spec.r84SlabsOK (G : Spec) (slabs : List (List (ℕ × ℕ × List ℕ × List Choice))) : Bool :=
  (List.range 32).all fun j => (G.r84Slab j).exactOK (slabs.getD j []) 11 2

end Erdos361.Certificates.T5bSevenfold
