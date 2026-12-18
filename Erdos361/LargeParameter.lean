module

public import Erdos361.ExtremalSet
public import Erdos361.PairBound
import Mathlib.Tactic.Linarith

public section

namespace Erdos361

/-- The complementary pairs below n give the exact maximum once the interval reaches n. -/
theorem maximumSize_eq_of_one_le {c : ℚ} (hc : 1 ≤ c) {n : ℕ} (hn : 0 < n) :
    maximumSize c n = ⌊c * n⌋₊ - (n + 1) / 2 := by
  classical
  have hnm : n ≤ ⌊c * n⌋₊ := by
    apply Nat.le_floor
    simpa using mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)
  unfold maximumSize
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    obtain ⟨hsub, hav⟩ := Finset.mem_filter.mp hA
    exact avoiding_card_le_pair_bound hn hnm (Finset.mem_powerset.mp hsub) hav
  · obtain ⟨A, hsub, hav, hcard⟩ := exists_avoiding_set_card n _ hn hnm
    rw [← hcard]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hav⟩)

/-- Rounding the interval endpoint down and the half-integer up costs at most
three halves before normalization. -/
theorem normalized_error_of_one_le {c : ℚ} (hc : 1 ≤ c) {n : ℕ} (hn : 0 < n) :
    |(maximumSize c n : ℚ) / n - (c - 1 / 2)| ≤ (3 / 2) / n := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hcn : (n : ℚ) ≤ c * n := by
    simpa using mul_le_mul_of_nonneg_right hc hnq.le
  have hceil : (n + 1) / 2 ≤ ⌊c * n⌋₊ := by
    have : n ≤ ⌊c * n⌋₊ := Nat.le_floor hcn
    omega
  have halflo : n ≤ 2 * ((n + 1) / 2) := by omega
  have halfhi : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
  have hlow : (n : ℚ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast halflo
  have hhigh : 2 * (((n + 1) / 2 : ℕ) : ℚ) ≤ n + 1 := by exact_mod_cast halfhi
  rw [maximumSize_eq_of_one_le hc hn, Nat.cast_sub hceil, div_sub' hnq.ne', abs_div,
    abs_of_pos hnq, div_le_div_iff_of_pos_right hnq, abs_le]
  constructor
  · linarith [Nat.lt_floor_add_one (c * n)]
  · linarith [Nat.floor_le (hnq.le.trans hcn)]

/-- For c at least one, period one and the constant entry c - 1/2 give a table
satisfying the main approximation statement. -/
theorem gcd_table_approximation_of_one_le (c ε : ℚ) (hc : 1 ≤ c) (hε : 0 < ε) :
    ∃ Q N : ℕ, 0 < Q ∧ 0 < N ∧ ∃ table : ℕ → ℚ, ∀ n ≥ N,
      |(maximumSize c n : ℚ) / n - table (n.gcd Q)| ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((3 / 2) / ε)
  have hNpos : 0 < N := by
    exact_mod_cast (div_pos (show (0 : ℚ) < 3 / 2 by norm_num) hε).trans hN
  refine ⟨1, N, by decide, hNpos, fun _ => c - 1 / 2, ?_⟩
  intro n hn
  have hnpos := hNpos.trans_le hn
  have hnq : (0 : ℚ) < n := by exact_mod_cast hnpos
  apply (normalized_error_of_one_le hc hnpos).trans
  exact (div_le_comm₀ hnq hε).mpr (hN.le.trans (by exact_mod_cast hn))

end Erdos361
