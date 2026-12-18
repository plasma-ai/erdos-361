module

public import Erdos361.Certificates.T3Receivers.Sound
import Erdos361.Certificates.T3Receivers.Blocks11
import Erdos361.Certificates.T3Receivers.Blocks13

/-!
# The T3 receiver certificate

`order11_bound` and `order13_bound`: at the indices `e = 11` and `e = 13`, with the target
normalized to `e - 1`, every branch `(C, Π)` of the linear program of the half-pair bound of row 18
has objective at most `s/4` at every cutoff `0 < s ≤ 4/9`. The rows are packing `μ_r ≤ s`, tail rows
`∑ μ ≤ (k + 1) s - 1` for words with `b - ∑ r_i ∈ C`, from the full tails of `C` at height `s`, and
zero-class rows `μ_0 + ∑ μ ≤ s + (k s - 1)_+` for words with `∑ r_i = b`.
-/

@[expose] public section

namespace Erdos361.Certificates.T3Receivers

/-- **Receiver certificate at order eleven.** -/
theorem order11_bound {C Q : Finset (ZMod 11)} {μ : ZMod 11 → ℝ} {s : ℝ} (hs0 : 0 < s)
    (hs : s ≤ 4 / 9) (h0 : (0 : ZMod 11) ∈ C) (hcard : 2 * C.card + 1 = 11)
    (hC : Disjoint C (C.image fun c => 10 - c)) (hQ : Disjoint Q (C.image fun c => 10 - c))
    (h0Q : (0 : ZMod 11) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod 11), 1 ≤ k → (∀ i, w i ∈ Q) →
      10 - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + s)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod 11), 1 ≤ k → (∀ i, w i ∈ Q) →
      ∑ i, w i = 10 → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / 11 ≤ s / 4 := by
  simpa using bound_of_blocks (e := 11) (bn := 10) (b := 10) rfl blocks11_cores blocks11_ok hs0
    hs h0 hcard hC hQ h0Q hμ hP hii hiii

/-- **Receiver certificate at order thirteen.** -/
theorem order13_bound {C Q : Finset (ZMod 13)} {μ : ZMod 13 → ℝ} {s : ℝ} (hs0 : 0 < s)
    (hs : s ≤ 4 / 9) (h0 : (0 : ZMod 13) ∈ C) (hcard : 2 * C.card + 1 = 13)
    (hC : Disjoint C (C.image fun c => 12 - c)) (hQ : Disjoint Q (C.image fun c => 12 - c))
    (h0Q : (0 : ZMod 13) ∉ Q) (hμ : ∀ r, 0 ≤ μ r) (hP : ∀ r ∈ insert 0 Q, μ r ≤ s)
    (hii : ∀ (k : ℕ) (w : Fin k → ZMod 13), 1 ≤ k → (∀ i, w i ∈ Q) →
      12 - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + s)
    (hiii : ∀ (k : ℕ) (w : Fin k → ZMod 13), 1 ≤ k → (∀ i, w i ∈ Q) →
      ∑ i, w i = 12 → μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1)) :
    (μ 0 + ∑ r ∈ Q, μ r) / 13 ≤ s / 4 := by
  simpa using bound_of_blocks (e := 13) (bn := 12) (b := 12) rfl blocks13_cores blocks13_ok hs0
    hs h0 hcard hC hQ h0Q hμ hP hii hiii

end Erdos361.Certificates.T3Receivers
