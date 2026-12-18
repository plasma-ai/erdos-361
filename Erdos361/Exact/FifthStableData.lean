module

public import Erdos361.Exact.Fifth
public import Erdos361.Exact.FifthProfileData

/-! # A retained core whose limiting mass meets the profile -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

structure FifthStableData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (P : ℝ → ℝ) (a s : ℝ) (N J : ℕ → ℕ) (A B : ℕ → Finset ℕ) (f : ℕ → ℝ) : Prop where
  D : FifthProfileData U S P a s
  hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 s)
  hJ : s = 4 / 21 → ∀ᶠ n in U, N n = J n
  hcut : 4 / 21 ≤ s → ∀ᶠ n in U, 4 * n ≤ 21 * (N n + 1)
  hf : Tendsto f U (𝓝 (P s))
  hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n
  hA : ∀ᶠ n in U, A n ⊆ Icc 1 (N n)
  hB : ∀ᶠ n in U, B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n
  hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0)

end Erdos361.Reciprocal
