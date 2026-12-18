module

public import Erdos361.Certificates.T3Pairs.Sound
import Erdos361.Certificates.T3Pairs.Blocks

/-!
# The T3 pairs certificate

`order7_bound` and `order9_bound`: at the indices `e = 7` and `e = 9`, with the target normalized
to `6` and `3`, every branch `(C, Π)` of the linear program of the moving half-pair bound
has objective at most `(3s - 1/2)/7` at every cutoff `s ∈ [2/5, 11/24]`. The rows are packing
`μ_r ≤ s`, tail rows `∑ μ ≤ k s - 11/20` for words with `b - ∑ r_i ∈ C`, and zero-class rows
`μ_0 + ∑ μ ≤ s + (k s - 1)_+` for words with `∑ r_i = b`, for words of length at most `7`.
`order9_quarter_bound` sharpens the order-nine bound to `s/4`.
-/

@[expose] public section

namespace Erdos361.Certificates.T3Pairs

/-- **Pairs certificate at order seven.** -/
theorem order7_bound {C Q : Finset (ZMod 7)} {μ : ZMod 7 → ℝ} {s : ℝ} (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 11 / 24) (h0 : (0 : ZMod 7) ∈ C) (hcard : 2 * C.card + 1 = 7)
    (hC : Disjoint C (C.image fun c => 6 - c)) (hQ : Disjoint Q (C.image fun c => 6 - c))
    (h0Q : (0 : ZMod 7) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod 7), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      6 - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 11 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod 7), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      ∑ i, w i = 6 → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / 7 ≤ (3 * s - 1 / 2) / 7 := by
  simpa using bound_of_blocks (e := 7) (bn := 6) (b := 6) rfl blocks7_cores blocks7_ok hlo hhi
    h0 hcard hC hQ h0Q hμ hP hii hiii

/-- **Pairs certificate at order nine.** -/
theorem order9_bound {C Q : Finset (ZMod 9)} {μ : ZMod 9 → ℝ} {s : ℝ} (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 11 / 24) (h0 : (0 : ZMod 9) ∈ C) (hcard : 2 * C.card + 1 = 9)
    (hC : Disjoint C (C.image fun c => 3 - c)) (hQ : Disjoint Q (C.image fun c => 3 - c))
    (h0Q : (0 : ZMod 9) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod 9), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      3 - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 11 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod 9), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      ∑ i, w i = 3 → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / 9 ≤ (3 * s - 1 / 2) / 7 := by
  simpa using bound_of_blocks (e := 9) (bn := 3) (b := 3) rfl blocks9_cores blocks9_ok hlo hhi
    h0 hcard hC hQ h0Q hμ hP hii hiii

/-- The order-nine duals cost at most `9 s/4` at `s = 11/24`. -/
private theorem blocks9_quarter : blocks9.all (quarterOK 9) = true := by decide +kernel

/-- **Pairs certificate at order nine, quarter form.** The order-nine branches have objective at
most `s/4` on the strip. -/
theorem order9_quarter_bound {C Q : Finset (ZMod 9)} {μ : ZMod 9 → ℝ} {s : ℝ} (hlo : 2 / 5 ≤ s)
    (hhi : s ≤ 11 / 24) (h0 : (0 : ZMod 9) ∈ C) (hcard : 2 * C.card + 1 = 9)
    (hC : Disjoint C (C.image fun c => 3 - c)) (hQ : Disjoint Q (C.image fun c => 3 - c))
    (h0Q : (0 : ZMod 9) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod 9), 2 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      3 - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 11 / 20)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod 9), 1 ≤ k → k ≤ 7 → (∀ i, w i ∈ Q) →
      ∑ i, w i = 3 → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / 9 ≤ s / 4 := by
  simpa using quarter_of_blocks (e := 9) (bn := 3) (b := 3) rfl blocks9_cores blocks9_ok
    blocks9_quarter hlo hhi h0 hcard hC hQ h0Q hμ hP hii hiii

end Erdos361.Certificates.T3Pairs
