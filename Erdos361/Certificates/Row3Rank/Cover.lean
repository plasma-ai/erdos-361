module

import Erdos361.Certificates.Row3Rank.Indices
public import Erdos361.Certificates.Row3Rank.Large
import Mathlib.Tactic.NormNum

/-!
# The rank bound of the doubled pair of row 3

The checked indices cover the odd indices from `17` through `511` with `e ∤ 15015`. For every
larger odd index, the checked knots bound the step integral. Both bounds are below
`μ = 3/55`.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Rank

/-- **The rank bound of the doubled pair of row 3.** At every odd index `e ≥ 17` with
`e ∤ 15015`, scales `λ ≥ a₀ = 1099/20000` that satisfy the rank claim with `ℓ₀ = 1/2 + a₀` give
an objective at most `μ = 3/55`. This is the statement of `Erdos361.Row3.DoubledRank`. -/
theorem rankBound_le : ∀ (e : ℕ), Odd e → 17 ≤ e → ¬ e ∣ 15015 → ∀ (ν : ℕ)
    (lam : ℕ → ℚ), 2 * ν + 1 ≤ e → (∀ j, 1 ≤ j → j ≤ ν → 1099 / 20000 ≤ lam j) →
    (∀ j j', 1 ≤ j → j ≤ j' → j' ≤ ν → lam j ≤ lam j') →
    (∀ (k : ℕ) (js : Fin k → ℕ), (∀ i, 1 ≤ js i ∧ js i ≤ ν) →
      (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 15015 →
        (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ ∑ i, js i * d / e) →
      1 / 2 + 1099 / 20000 ≤ ∑ i, lam (js i)) →
    (67 / 220 - 1099 / 20000 + ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - lam j)) / e ≤ 3 / 55 := by
  intro e he h17 hM ν lam hν ha _hmono hclaim
  have hrank : RankBound e ν lam := fun k js hjs hd => by
    have := hclaim k js hjs hd
    norm_num at this ⊢
    exact this
  by_cases h511 : e ≤ 511
  · have hm : e ∈ Kernel.indexRange := by
      rw [Kernel.indexRange, List.mem_filter, List.mem_range']
      refine ⟨⟨(e - 17) / 2, by omega, ?_⟩, ?_⟩
      · obtain ⟨k, hk⟩ := he
        omega
      · have hmod : Nat.beq (Nat.mod 15015 e) 0 = false :=
          beq_eq_false_iff_ne.mpr fun h => hM (Nat.dvd_of_mod_eq_zero h)
        simp [hmod]
    rw [← indices_e] at hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact (indexOK_sound (List.all_eq_true.mp indices_ok r hr) (by omega) (by decide)
      hν ha hrank).trans (by norm_num)
  · have h513 : 513 ≤ e := by
      obtain ⟨k, hk⟩ := he
      omega
    exact (bound_large he h513 hν ha hrank).trans (by norm_num)

end Erdos361.Certificates.Row3Rank
