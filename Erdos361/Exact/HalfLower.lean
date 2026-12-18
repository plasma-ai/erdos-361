module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A two-interval lower bound near one half

For a multiple of six use all terms from n / 3 through the smaller of M and
n / 2. Below the midpoint the deficit n - 2 * M also permits an initial segment.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The high interval plus the first L positive integers. -/
def halfWitness (n M L : ℕ) : Finset ℕ :=
  Finset.Icc 1 L ∪ Finset.Icc (n / 3) (min M (n / 2))

theorem halfWitness_card {n M L : ℕ} (hM : n / 3 ≤ M) (hL : L < n / 3) :
    (halfWitness n M L).card = min M (n / 2) - n / 3 + 1 + L := by
  have hd : Disjoint (Finset.Icc 1 L) (Finset.Icc (n / 3) (min M (n / 2))) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      (Nat.not_lt_of_ge (Finset.mem_Icc.mp hy).1) (lt_of_le_of_lt (Finset.mem_Icc.mp hx).2 hL)
  rw [halfWitness, Finset.card_union_of_disjoint hd, Nat.card_Icc, Nat.card_Icc]
  omega

/-- At most two high terms leave room for the entire initial segment.
Three or more high terms alone exceed n, by distinctness. -/
theorem halfWitness_avoids {n M L : ℕ} (hn : 6 ∣ n) (hM : n / 3 ≤ M) (hL : L < n / 3)
    (htri : L * (L + 1) / 2 ≤ n - 2 * M) :
    Avoids (halfWitness n M L) n := by
  let B := min M (n / 2)
  intro S hS hsum
  let A := S.filter (fun x => x ≤ L)
  let H := S.filter (fun x => ¬ x ≤ L)
  have hsplit : (∑ x ∈ A, x) + (∑ x ∈ H, x) = n :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => x ≤ L) (fun x => x)).trans hsum
  have hb (x : ℕ) (hx : x ∈ H) : n / 3 ≤ x ∧ x ≤ B := by
    obtain ⟨hmem, hhigh⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp (Finset.mem_powerset.mp hS hmem) with hlo | hhi
    · exact (hhigh (Finset.mem_Icc.mp hlo).2).elim
    · exact Finset.mem_Icc.mp hhi
  have hlow : A ⊆ Finset.range (L + 1) := fun _ hx =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
  have hle := Finset.sum_le_sum_of_subset (f := fun x => x) hlow
  rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm] at hle
  have hB : 0 < B ∧ n - 2 * M + 2 * B = n := by unfold B; omega
  by_cases hcard : H.card ≤ 1
  · have htop := Finset.sum_le_sum (s := H) (fun x hx => (hb x hx).2)
    rw [Finset.sum_const, smul_eq_mul] at htop
    have := Nat.mul_le_mul_right B hcard
    omega
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (show 1 < H.card by omega)
  have hxb := hb x hx
  have hyb := hb y hy
  by_cases htwo : H.card = 2
  · have hlt : ∃ z ∈ H, z < B := by
      by_cases h : x < B
      · exact ⟨x, hx, h⟩
      · exact ⟨y, hy, by omega⟩
    have htop := Finset.sum_lt_sum (s := H) (fun z hz => (hb z hz).2) hlt
    rw [Finset.sum_const, smul_eq_mul, htwo] at htop
    omega
  · have hlt : ∃ z ∈ H, n / 3 < z := by
      by_cases h : n / 3 < x
      · exact ⟨x, hx, h⟩
      · exact ⟨y, hy, by omega⟩
    have hbot := Finset.sum_lt_sum (s := H) (fun z hz => (hb z hz).1) hlt
    rw [Finset.sum_const, smul_eq_mul] at hbot
    have := Nat.mul_le_mul_right (n / 3) (show 3 ≤ H.card by omega)
    omega

/-- A lower bound at every endpoint M at least n / 3, including M above n / 2. -/
theorem half_interval_lower {n M L : ℕ} (hn : 6 ∣ n) (hM : n / 3 ≤ M) (hL : L < n / 3)
    (htri : L * (L + 1) / 2 ≤ n - 2 * M) :
    min M (n / 2) - n / 3 + 1 + L ≤ intervalMaximumSize M n := by
  have hsub : halfWitness n M L ⊆ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_union.mp hx with hlo | hhi
    · have := Finset.mem_Icc.mp hlo
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    · have := Finset.mem_Icc.mp hhi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← halfWitness_card hM hL]
  exact le_intervalMaximumSize hsub (halfWitness_avoids hn hM hL htri)

/-- For endpoints at or above the midpoint, the high interval alone suffices. -/
theorem half_interval_lower_of_ge_half {n M : ℕ} (hn : 6 ∣ n) (hn0 : 0 < n)
    (hM : n / 2 ≤ M) : n / 6 + 1 ≤ intervalMaximumSize M n := by
  have h := half_interval_lower (M := M) (L := 0) hn (by omega) (by omega) (by simp)
  omega


end Erdos361.Reciprocal
