module

public import Erdos361.Exact.OuterTableRows
import Erdos361.Exact.OuterTableFlags
import Erdos361.Exact.OuterTablePower
import Erdos361.Exact.OuterActive
import Erdos361.Exact.OuterPlateau
import Erdos361.Exact.OuterPower
import Erdos361.Exact.OuterPrime
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Positivity

/-! # Local bounds for both columns of the finite outer table -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private def OuterLocalBounds (r : OuterRow) (k N n : ℕ) (ε : ℝ) : Prop :=
  r.low k N n ≤ intervalMaximumSize N n ∧
  r.high k N n ≤ intervalMaximumSize (n - N - 1) n ∧
  ∀ A : Finset ℕ, Avoids A n → ((r.sites k N n \ A).card : ℝ) ≤ ε * n →
    (A ⊆ Icc 1 N → A.card ≤ r.low k N n) ∧
    (A ⊆ Icc 1 (n - N - 1) → A.card ≤ r.high k N n)

private theorem outer_local_prime_budget {K n H : ℕ} (hn : 2 * K ≤ n)
    (hH : (H : ℝ) ≤ 1 / (2 * (K : ℝ) + 1) * n) : K * (H + 1) ≤ n := by
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hH
  have h : H * (2 * K + 1) ≤ n := by exact_mod_cast hH
  rw [mul_comm, add_mul, mul_assoc, one_mul] at h
  rw [mul_add, mul_one]
  omega

/-- Each row has its own tolerance, uniform in the eligible targets. -/
private theorem outer_local_row {k : ℕ} {s : ℝ} (hk : 6 ≤ k)
    (hl : 1 / ((k : ℝ) + 1) < s) (hu : s < 1 / (k : ℝ)) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) (r : OuterRow) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, OuterTarget k n → r.Valid k s n →
      OuterLocalBounds r k (N n) n ε := by
  by_cases hv : ∃ n, r.Valid k s n
  swap
  · exact ⟨1, zero_lt_one, Eventually.of_forall fun n _ h => (hv ⟨n, h⟩).elim⟩
  obtain ⟨_, hv⟩ := hv
  cases r with
  | active =>
    change bandJoin k ≤ s at hv
    rw [bandJoin, bandBaseline, mul_one_div] at hv
    obtain ⟨ε, hε, h⟩ := outer_active hk hv hu hN
    refine ⟨ε, hε, ?_⟩
    filter_upwards [h] with n hn
    intro ht _
    obtain ⟨hlow, hhigh, hleft, hright⟩ := hn (ht.even hk) (ht _ (by omega) le_rfl)
    exact ⟨hlow, hhigh, fun A ha hh =>
      ⟨fun hA => hleft A hA ha hh, fun hA => hright A hA ha hh⟩⟩
  | plateau =>
    have hl' : 1 / ((k + 1 : ℕ) : ℝ) < s := by simpa only [Nat.cast_add, Nat.cast_one]
    have hu' : s ≤ (((k + 1 : ℕ) : ℝ) + 2) /
        (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by
      simpa only [bandJoin, bandBaseline, mul_one_div, Nat.cast_add, Nat.cast_one,
        add_assoc, show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num] using hv.1
    obtain ⟨ε, hε, h⟩ := outer_plateau_local (by omega : 7 ≤ k + 1) hl' hu' hN
    refine ⟨ε, hε, ?_⟩
    filter_upwards [h] with n hn
    intro ht hr
    obtain ⟨hlow, hhigh, hleft, hright⟩ := hn (ht.pair hr.2)
    exact ⟨hlow, hhigh, fun A ha hh =>
      ⟨fun hA => hleft A hA ha hh, fun hA => hright A hA ha hh⟩⟩
  | power q =>
    obtain ⟨hlo, hhi, hp, _⟩ := hv
    obtain ⟨p, hp, hpq, hgap⟩ := outer_table_power hk hu hlo hhi hp
    have hs : 0 < s := lt_trans (by positivity) hl
    have hs' : s < 1 / 2 := hu.trans_le
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2 ≤ k by omega)))
    obtain ⟨ε, hε, h⟩ := outer_power_least (by omega : 8 ≤ q) hp hpq hs hs' hgap hN
    refine ⟨ε, hε, ?_⟩
    filter_upwards [h] with n hn
    intro _ hr
    obtain ⟨hlow, hhigh, hleft, hright⟩ := hn hr.2.2.2.symm
    exact ⟨hlow, hhigh, fun A ha hh =>
      ⟨fun hA => (hleft A hA ha hh).1, fun hA => (hright A hA ha hh).1⟩⟩
  | prime p =>
    obtain ⟨hp, hlo, hhi, _⟩ := hv
    obtain ⟨hp₁, hs, hs', hd⟩ := outer_table_prime hk hl hu hp hlo hhi
    obtain ⟨K, hupper⟩ := outer_prime_upper hp hp₁ hs hs' hN
    refine ⟨1 / (2 * (K : ℝ) + 1), by positivity, ?_⟩
    filter_upwards [outer_prime_lower hp hp₁ hs hs' hN, hupper, eventually_ge_atTop (2 * K)]
      with n hlower hupper hn
    intro ht hr
    obtain ⟨hlow, hhigh⟩ := hlower (ht.even hk) hr.2.2.2 (hd n ht)
    exact ⟨hlow, hhigh, fun A ha hh =>
      hupper (ht.even hk) hr.2.2.2 (hd n ht) A ha (outer_local_prime_budget hn hh)⟩

/-- Take the smallest tolerance in the fixed finite list before testing
which rows are valid at the current target. -/
theorem outer_table_local {k : ℕ} {s : ℝ} (hk : 6 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s)
    (hu : s < 1 / (k : ℝ)) {N : ℕ → ℕ}
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, OuterTarget k n →
      outerBandLow k s (N n) n ≤ intervalMaximumSize (N n) n ∧
      outerBandHigh k s (N n) n ≤ intervalMaximumSize (n - N n - 1) n ∧
      ∀ r : OuterRow, r.Valid k s n → ∀ A : Finset ℕ, Avoids A n →
        ((r.sites k (N n) n \ A).card : ℝ) ≤ ε * n →
        (A ⊆ Icc 1 (N n) → A.card ≤ outerBandLow k s (N n) n) ∧
        (A ⊆ Icc 1 (n - N n - 1) → A.card ≤ outerBandHigh k s (N n) n) := by
  classical
  choose δ hδ hrow using outer_local_row hk hl hu hN
  obtain ⟨r₀, _, hmin⟩ := (outerRowList k).exists_min_image δ
    ⟨.active, by simp [outerRowList]⟩
  refine ⟨δ r₀, hδ r₀, ?_⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ r ∈ outerRowList k, OuterTarget k n → r.Valid k s n →
      OuterLocalBounds r k (N n) n (δ r) :=
    (eventually_all_finset _).mpr fun r _ => hrow r
  filter_upwards [hall] with n hn
  intro ht
  have hlocal (r : OuterRow) (hr : r ∈ outerRows k s n) :=
    hn r (mem_filter.mp hr).1 ht (mem_outerRows.mp hr)
  refine ⟨Finset.sup_le fun r hr => (hlocal r hr).1,
    Finset.sup_le fun r hr => (hlocal r hr).2.1, ?_⟩
  intro r hr A ha hh
  have hmem := mem_outerRows.mpr hr
  have hle := mul_le_mul_of_nonneg_right (hmin r (mem_filter.mp hmem).1) (Nat.cast_nonneg n)
  obtain ⟨hlow, hhigh⟩ := (hlocal r hmem).2.2 A ha (hh.trans hle)
  exact ⟨fun hA => (hlow hA).trans (le_sup (f := OuterRow.low k (N n) n) hmem),
    fun hA => (hhigh hA).trans (le_sup (f := OuterRow.high k (N n) n) hmem)⟩

end Erdos361.Reciprocal
