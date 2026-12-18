module

public import Erdos361.Certificates.T7CapOrders.Rows
import Erdos361.Certificates.T7CapOrders.Blocks
import Erdos361.Certificates.T7CapOrders.Sound

/-!
# The small orders of the pair cap at 23/60

`smallOrders_bound`: at the indices `e = 9, 11, 13`, with the target `3` at `e = 9` and `e - 1`
otherwise, every branch `(C, Π)` of the linear program of the pair cap on multiples of `420`
has objective at most `1/12`. The blocks of `Blocks` list
every core of each index with the dual certificates of all its branches, and `bound_of_blocks`
applies them.
-/

@[expose] public section

namespace Erdos361.Certificates.T7CapOrders

/-- **The small orders of the pair cap at `23/60`.** At the indices `9, 11, 13`, every branch
`(C, Π)` with `0 ∈ C`, `|C| = (e - 1)/2`, `C` and `Π` disjoint from `b - C` and `0 ∉ Π`, whose
nonnegative masses satisfy the rows `BranchRows`, has `(μ 0 + ∑_{r ∈ Π} μ r)/e ≤ 1/12`. -/
theorem smallOrders_bound (e : ℕ) (he : e ∈ ({9, 11, 13} : Finset ℕ)) (C Q : Finset (ZMod e))
    (μ : ZMod e → ℚ) (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c))
    (hQ : Disjoint Q (C.image fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r)
    (hrows : BranchRows e (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) C Q μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ 1 / 12 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact bound_of_blocks (bn := 3) (by decide) blocks9_cores blocks9_ok h0 hcard hC hQ h0Q hμ
      hrows
  · exact bound_of_blocks (bn := 10) (by decide) blocks11_cores blocks11_ok h0 hcard hC hQ h0Q
      hμ hrows
  · exact bound_of_blocks (bn := 12) (by decide) blocks13_cores blocks13_ok h0 hcard hC hQ h0Q
      hμ hrows

end Erdos361.Certificates.T7CapOrders
