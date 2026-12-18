module

public import Erdos361.Exact.CriticalMultiples
public import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.OuterCore
import Mathlib.Tactic.Linarith

/-!
# Extending a quarter-density prefix

If a submonoid contains nearly n/16 positive members through n/4,
the outer core theorem puts them all in the zero class modulo four.
One or two copies of a nonmultiple beyond that prefix leave a
multiple of four large enough to complete from the prefix.
-/

@[expose] public section

open Filter Topology Finset
open scoped Classical

namespace Erdos361.Reciprocal

private theorem four_divides {S : AddSubmonoid ℕ} {n z : ℕ} {C : Finset ℕ}
    (h6 : 6 ∣ n) (h4 : ¬ 4 ∣ n) (hn : 100000 ≤ n) (hmiss : n ∉ S)
    (hC : C ⊆ Icc 1 (n / 4)) (hCS : ∀ x ∈ C, x ∈ S)
    (hsize : 2499 * n ≤ 40000 * C.card) (hz : z ∈ S) (hzN : 20 * z ≤ 9 * n) : 4 ∣ z := by
  have hq : 4 = leastNondivisor n := by
    have hlo := two_le_leastNondivisor n
    have hnd := leastNondivisor_not_dvd (show 0 < n by omega)
    have hhi : leastNondivisor n ≤ 4 :=
      le_of_not_gt fun h => h4 (dvd_of_lt_leastNondivisor (by decide) h)
    by_contra h
    rcases show leastNondivisor n = 2 ∨ leastNondivisor n = 3 by omega with h | h <;>
      rw [h] at hnd <;> omega
  have hdiv := outer_core hq hC hCS hmiss (by omega) (by omega) (by omega)
  have hsub : C ⊆ multiplesInInterval (n / 4) 4 := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hC hx)
    have := hdiv x hx
    exact mem_image.mpr ⟨x / 4, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  by_contra h
  obtain ⟨t, ht, htN, ht4⟩ : ∃ t ∈ S, 10 * t ≤ 9 * n ∧ 4 ∣ n - t := by
    by_cases h2 : z % 4 = 2
    · exact ⟨z, hz, by omega, by omega⟩
    exact ⟨z + z, S.add_mem hz hz, by omega, by omega⟩
  have hav : Avoids C (n - t) := by
    intro B hB heq
    apply hmiss
    have hmem : n - t ∈ S := heq ▸ S.sum_mem fun x hx => hCS x (mem_powerset.mp hB hx)
    simpa only [Nat.sub_add_cancel (show t ≤ n by omega)] using S.add_mem hmem ht
  apply forbid_deficit_of_multiples (q := 4) (k := 5) (N := n / 4) (B := ∅)
    (by decide) hav (empty_subset _)
  · simpa
  · rw [sum_empty, card_sdiff_of_subset hsub, multiplesInInterval_card _ (by decide : 0 < 4)]
    omega
  · omega
  · simp

/-- All terms of the monoid through nine twentieths of the target
eventually lie in the zero class modulo four. -/
theorem four_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 6 ∣ n ∧ ¬ 4 ∣ n)
    (hm : 1 / 16 ≤ P (1 / 4)) :
    ∀ᶠ n in U, ∀ z ∈ S n, 20 * z ≤ 9 * n → 4 ∣ z := by
  let C (n : ℕ) := (Icc 1 (n / 4)).filter (· ∈ S n)
  have hlim : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P (1 / 4))) := by
    have hflo (n : ℕ) : ⌊1 / (4 : ℝ) * n⌋₊ = n / 4 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 4
    simpa only [prefixDensity, hflo, C, semigroupPrefixCard] using hP.tendsto (1 / 4)
  filter_upwards [hd, hP.omits, hP.le_atTop (eventually_ge_atTop 100000),
    hlim.eventually (lt_mem_nhds (by linarith : 2499 / 40000 < P (1 / 4)))]
    with n h hmiss hn hcard
  rw [lt_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)] at hcard
  have hsize : 2499 * n ≤ 40000 * (C n).card := by
    exact_mod_cast (show 2499 * (n : ℝ) ≤ 40000 * (C n).card by linarith)
  exact fun _ hz => four_divides h.1 h.2 hn hmiss (filter_subset _ _)
    (fun _ hx => (mem_filter.mp hx).2) hsize hz

end Erdos361.Reciprocal
