module

public import Erdos361.Certificates.Row0FixedTop.Data
public import Erdos361.Certificates.Row0FixedTop.Sound
import Erdos361.Certificates.Row0Missing13.CensusBounds

/-! # The fixed-top pair search as a statement about cyclic supports -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row0FixedTop

open Row0Missing13.CensusKernel

/-- At the orders `8, 9, 16, 19, 23, 27` and a nonzero target divisible by the order's gcd with
`60060`, a support of rank at least `pairRank d - 1` containing zero whose fourfold sumset omits
the target has no label `v` outside it for which `m * v` plus `4 - m` support labels avoids the
target for each `1 ≤ m ≤ 3`. -/
theorem pair_extra_excluded {d b : ℕ} [NeZero d]
    (hd : d = 8 ∨ d = 9 ∨ d = 16 ∨ d = 19 ∨ d = 23 ∨ d = 27)
    (hb0 : 0 < b) (hbd : b < d) (hg : Nat.gcd d 60060 ∣ b) {W : Finset (ZMod d)}
    (h0 : (0 : ZMod d) ∈ W) (hcard : pairRank d - 1 ≤ W.card)
    (hmiss : (b : ZMod d) ∉ (W + W) + (W + W)) {v : ZMod d} (hv : v ∉ W)
    (h₁ : (b : ZMod d) ∉ v +ᵥ ((W + W) + W)) (h₂ : (b : ZMod d) ∉ (v + v) +ᵥ (W + W))
    (h₃ : (b : ZMod d) ∉ (v + v + v) +ᵥ W) : False := by
  have hmem : (d, b) ∈ pairCases := by
    simp only [pairCases, List.mem_flatMap, List.mem_filterMap]
    refine ⟨d, by simp only [List.mem_cons, List.not_mem_nil]; omega, b,
      List.mem_range'_1.mpr ⟨hb0, by change b < 1 + (d - 1); omega⟩, ?_⟩
    have hz : Nat.mod b (Nat.gcd d 60060) = 0 := Nat.mod_eq_zero_of_dvd hg
    simp [hz]
  have hok := List.all_eq_true.mp pairCases_ok _ hmem
  have hsize : 1 ≤ pairRank d - 1 := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hthree : power 3 W = (W + W) + W := by
    change power 2 W + W = _
    rw [power_two]
  exact pairOK_sound hok hbd hsize h0 hcard (by rwa [power_four]) hv (by rwa [hthree])
    (by rwa [power_two]) h₃

end Erdos361.Certificates.Row0FixedTop
