module

public import Erdos361.Exact.SevenEarlyData

/-! # Saturated pairs on the order-seven ramp below eight twenty-sevenths -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The two projected supports, with all positive-mass labels in the
larger support and a common tail height on their sumset. -/
structure SevenEarlySat (_D : SevenEarlyData U S P a s) (e : ℕ) (b : ZMod e)
    (A B : Finset (ZMod e)) (ell : ℝ) : Prop where
  he : 7 ≤ e
  hodd : Odd e
  hn : ¬ e ∣ 60
  hb₀ : b ≠ 0
  hA₀ : 0 ∈ A
  hsub : A ⊆ B
  hsize : 2 * (A.card + B.card) = e + 1
  hcard : 2 * (A + B).card + 1 = e
  hmiss : b ∉ A + B + (A + B)
  hthree : b ∉ B + B + B
  hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b
  hT : ∀ c ∈ A + B, LabelTail U S e c (1 - ell)
  hB : ∀ μ lam, LabelProfile U S s e μ lam → ∀ r, 0 < μ r → r ∈ B

variable {D : SevenEarlyData U S P a s} {e : ℕ} {b : ZMod e} {A B : Finset (ZMod e)} {ell : ℝ}

theorem SevenEarlySat.hB₀ (H : SevenEarlySat D e b A B ell) : 0 ∈ B :=
  H.hsub H.hA₀

theorem SevenEarlySat.hzero (H : SevenEarlySat D e b A B ell) : (0 : ZMod e) ∈ A + B := by
  simpa using Finset.add_mem_add H.hA₀ H.hB₀

end Erdos361.Reciprocal
