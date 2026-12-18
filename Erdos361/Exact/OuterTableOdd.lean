module

public import Erdos361.Exact.OuterTableFlags
import Erdos361.Exact.OuterOdd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The odd progression under both cutoff conventions at the outer join -/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

/-- The join is integral on this progression, so reflection removes
one site from the prefix at the join. -/
private theorem outer_odd_reflection {k n : ℕ} (hk : 6 ≤ k)
    (hd : (k + 1) * (k + 2) ∣ n) :
    n - ⌊(1 - bandJoin k) * n⌋₊ - 1 = ⌊bandJoin k * n⌋₊ - 1 := by
  obtain ⟨D, hn⟩ := hd
  have he : bandJoin k * n = (((k + 3) * D : ℕ) : ℝ) := by
    rw [bandJoin, bandBaseline, hn]
    push_cast
    field_simp
  have hle : (k + 3) * D ≤ n := by
    rw [hn]
    exact Nat.mul_le_mul_right D (by nlinarith only [hk])
  rw [sub_mul, one_mul, he, ← Nat.cast_sub hle, Nat.floor_natCast, Nat.floor_natCast]
  omega

/-- The active row bounds the low count. The plateau row bounds
the high count at the complementary cutoff. -/
theorem outer_table_odd {k : ℕ} {s : ℝ} (hk : 6 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, OuterTarget k n → s = bandJoin k →
      2 ∣ k → k + 2 ∣ n →
      let M := ⌊s * n⌋₊
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      (∀ A ⊆ Icc 1 M, Avoids A n →
        (((Ioc (n / (k + 2)) M).filter (fun x => x % 2 = 1) \ A).card : ℝ) ≤ ε * n →
        A.card ≤ outerBandLow k s M n) ∧
      (∀ A ⊆ Icc 1 (n - N - 1), Avoids A n →
        (((Ioc (n / (k + 2)) N).filter (fun x => x % 2 = 1) \ A).card : ℝ) ≤ ε * n →
        A.card ≤ outerBandHigh k s N n) := by
  by_cases he : 2 ∣ k
  swap
  · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ _ h => (he h).elim⟩
  obtain ⟨ε, hε, hlocal⟩ := outer_odd_local hk he
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hlocal] with n hn
  intro ht hs _ hd
  subst s
  have hpair := ht.pair hd
  rw [outer_odd_reflection hk hpair]
  obtain ⟨hlo, hhi⟩ := hn hpair
  constructor
  · intro A hA ha hh
    have hmem : OuterRow.active ∈ outerRows k (bandJoin k) n := mem_outerRows.mpr le_rfl
    exact (hlo A hA ha hh).trans (le_sup (f := OuterRow.low k ⌊bandJoin k * n⌋₊ n) hmem)
  · intro A hA ha hh
    have hmem : OuterRow.plateau ∈ outerRows k (bandJoin k) n := mem_outerRows.mpr ⟨le_rfl, hd⟩
    exact (hhi A hA ha hh).trans ((Nat.le_succ _).trans
      (le_sup (f := OuterRow.high k (⌊bandJoin k * n⌋₊ - 1) n) hmem))

end Erdos361.Reciprocal
