module

public import Erdos361.Exact.OuterLowData
public import Erdos361.UpperBound.Outer.Bands.CoupledRows
public import Erdos361.UpperBound.Outer.LowBands.Band9Residual

/-! # Sparse phases and rank at the join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {k : ℕ}

theorem outer_low_sparse (D : OuterProfileData U S P a s k) (R : OuterLowResidual U S k) :
    ∀ᶠ n : ℕ in U, SparsePhases (S n) n (leastPositive (S n)) ⌊bandJoin k * n⌋₊
      (if k ≤ 7 then 32 else 30) := by
  let J := if k ≤ 7 then 32 else 30
  have hfibs : ∀ᶠ n : ℕ in U, ∀ d ∈ Finset.range J, 0 < d → d ∣ leastPositive (S n) →
      ¬ d ∣ n → ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d
        ⌊bandJoin k * n⌋₊ r).card ≤ leastPositive (S n) / d := by
    refine (eventually_all_finset _).mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · exact Eventually.of_forall fun _ h => absurd h (lt_irrefl 0)
    · exact (R.sparse d hd0 (Finset.mem_range.mp hd)).mono fun _ h _ => h
  filter_upwards [D.hx, hfibs] with n hx hfib
  exact sparsePhases_of_fibers hx (leastPositive_mem hx)
    fun d hd hJ => hfib d (Finset.mem_range.mpr hJ) hd

theorem outer_low_sparse89 (D : OuterProfileData U S P a s k) (R : OuterLowResidual U S k)
    (hk : 8 ≤ k) : ∀ᶠ n : ℕ in U,
      SparsePhases (S n) n (leastPositive (S n)) ⌊bandJoin k * n⌋₊ 30 ∧
      ∃ d : ℕ, (if k = 9 then 40 else 44) ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        k * ((projectedBandRow (S n) (leastPositive (S n)) ⌊bandJoin k * n⌋₊ d).card - 1) + 2 ≤ d := by
  filter_upwards [outer_low_sparse D R, R.top] with n hs ⟨d, hd, hdx, hdn, hr, _⟩
  rw [show (if k ≤ 7 then 32 else 30 : ℕ) = 30 by simp [show ¬ k ≤ 7 by omega]] at hs
  refine ⟨hs, d, hd, hdx, hdn, ?_⟩
  rw [projectedBandRow_eq_image, image_cast_rowResidues hdx]
  exact hr

end Erdos361.Reciprocal
