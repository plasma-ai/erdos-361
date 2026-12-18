module

import Erdos361.Certificates.A1Rank.Indices
public import Erdos361.Certificates.A1Rank.Large
import Mathlib.Tactic.NormNum

/-!
# The rank bound of the doubled pair

The checked indices cover the odd indices from `11` through `511`, except for
`13, 15, 21, 35, 105`. For every larger odd index, the checked knots bound the step integral.
Both bounds are below `μ = 3/55`.
-/

@[expose] public section

namespace Erdos361.Certificates.A1Rank

/-- **The rank bound of the doubled pair.** At every odd index `e ≥ 11` other than `13` with
`e ∤ 105`, scales `λ ≥ a₀ = 327/5000` that satisfy the rank claim with `ℓ₀ = 1/2 + a₀` give an
objective at most `μ = 3/55`. This is the statement of `Erdos361.A1.DoubledRank`. -/
theorem rankBound_le : ∀ (e : ℕ), Odd e → 11 ≤ e → e ≠ 13 → ¬ e ∣ 105 → ∀ (ν : ℕ)
    (lam : ℕ → ℚ), 2 * ν + 1 ≤ e → (∀ j, 1 ≤ j → j ≤ ν → 327 / 5000 ≤ lam j) →
    (∀ j j', 1 ≤ j → j ≤ j' → j' ≤ ν → lam j ≤ lam j') →
    (∀ (k : ℕ) (js : Fin k → ℕ), (∀ i, 1 ≤ js i ∧ js i ≤ ν) →
      (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 105 →
        (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ ∑ i, js i * d / e) →
      1 / 2 + 327 / 5000 ≤ ∑ i, lam (js i)) →
    (67 / 220 - 327 / 5000 + ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - lam j)) / e ≤ 3 / 55 := by
  intro e he h11 h13 h105 ν lam hν ha _hmono hclaim
  have hrank : RankBound e ν lam := fun k js hjs hd => by
    have := hclaim k js hjs hd
    norm_num at this ⊢
    exact this
  by_cases h511 : e ≤ 511
  · have hm : e ∈ Kernel.indexRange := by
      rw [Kernel.indexRange, List.mem_filter, List.mem_range']
      refine ⟨⟨(e - 11) / 2, by omega, ?_⟩, ?_⟩
      · obtain ⟨k, hk⟩ := he
        omega
      · have h15 : e ≠ 15 := by rintro rfl; exact h105 (by decide)
        have h21 : e ≠ 21 := by rintro rfl; exact h105 (by decide)
        have h35 : e ≠ 35 := by rintro rfl; exact h105 (by decide)
        have h105' : e ≠ 105 := by rintro rfl; exact h105 (by decide)
        simp [show Nat.beq e 13 = false from beq_eq_false_iff_ne.mpr h13,
          show Nat.beq e 15 = false from beq_eq_false_iff_ne.mpr h15,
          show Nat.beq e 21 = false from beq_eq_false_iff_ne.mpr h21,
          show Nat.beq e 35 = false from beq_eq_false_iff_ne.mpr h35,
          show Nat.beq e 105 = false from beq_eq_false_iff_ne.mpr h105']
    rw [← indices_e] at hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact (indexOK_sound (List.all_eq_true.mp indices_ok r hr) (by omega) (by decide)
      hν ha hrank).trans (by norm_num)
  · have h513 : 513 ≤ e := by
      obtain ⟨k, hk⟩ := he
      omega
    exact (bound_large he h513 hν ha hrank).trans (by norm_num)

end Erdos361.Certificates.A1Rank
