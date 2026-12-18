module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Erdos361.Certificates.T7CapRanks.Indices
import Erdos361.Certificates.T7CapRanks.Large
import Mathlib.Tactic.NormNum

/-!
# The ranks of the pair cap at 23/60

At every odd index `e ≥ 17` other than `21, 35, 105`, `ranks_bound` gives the pair cap `1/12`
on multiples of `420` when the least-element scales satisfy `RankBound`.
The checked indices cover this range through `199`, with the bound `1501/18360`. For every
larger odd index, the checked knots bound the step integral by `2978449/36083520`.
-/

@[expose] public section

namespace Erdos361.Certificates.T7CapRanks

/-- **The ranks of the pair cap at `23/60`.** At every odd index `e ≥ 17` other than
`21, 35, 105`, every `ν ≤ (e - 1)/2` and every nondecreasing assignment `λ ≥ 1/24` of scales to
the ranks `1, …, ν` that satisfies the rank claim with `ℓ₀ = 13/24` gives
`(s - a₀ + ∑_{j ≤ ν} (s - λ j))/e ≤ 1/12` at `s = 23/60` and `a₀ = 1/24`. -/
theorem ranks_bound (e : ℕ) (he : Odd e) (h17 : 17 ≤ e) (hex : e ∉ ({21, 35, 105} : Finset ℕ))
    (ν : ℕ) (lam : ℕ → ℚ) (hν : 2 * ν + 1 ≤ e) (ha : ∀ j, 1 ≤ j → j ≤ ν → 1 / 24 ≤ lam j)
    (_hmono : ∀ j j', 1 ≤ j → j ≤ j' → j' ≤ ν → lam j ≤ lam j')
    (hrank : ∀ (k : ℕ) (js : Fin k → ℕ), (∀ i, 1 ≤ js i ∧ js i ≤ ν) →
      (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 105 →
        (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ ∑ i, js i * d / e) →
      13 / 24 ≤ ∑ i, lam (js i)) :
    (23 / 60 - 1 / 24 + ∑ j ∈ Finset.Icc 1 ν, (23 / 60 - lam j)) / e ≤ 1 / 12 := by
  by_cases h199 : e ≤ 199
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hex
    obtain ⟨h21, h35, h105⟩ := hex
    have hm : e ∈ Kernel.indexRange := by
      rw [Kernel.indexRange, List.mem_filter, List.mem_range']
      refine ⟨⟨(e - 17) / 2, by omega, ?_⟩, ?_⟩
      · obtain ⟨k, hk⟩ := he
        omega
      · simp [show Nat.beq e 21 = false from beq_eq_false_iff_ne.mpr h21,
          show Nat.beq e 35 = false from beq_eq_false_iff_ne.mpr h35,
          show Nat.beq e 105 = false from beq_eq_false_iff_ne.mpr h105]
    rw [← indices_e] at hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact (indexOK_sound (List.all_eq_true.mp indices_ok r hr) (by omega) (by decide)
      hν ha hrank).trans (by norm_num)
  · have h201 : 201 ≤ e := by
      obtain ⟨k, hk⟩ := he
      omega
    exact (bound_large he h201 hν ha hrank).trans (by norm_num)

end Erdos361.Certificates.T7CapRanks
