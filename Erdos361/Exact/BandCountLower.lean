module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A two-interval witness below a reciprocal cutoff

The deficit n - kM permits an initial segment with triangular sum
strictly below that deficit plus the loss from k distinct top terms.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- At most k distinct terms through M have sum at most kM minus the
triangular number of k - 1. -/
private theorem band_sum_upper {S : Finset ℕ} {k M : ℕ} (hc : S.card ≤ k) (hM : k ≤ M)
    (hs : ∀ x ∈ S, x ≤ M) : 2 * (∑ x ∈ S, x) + k * k ≤ 2 * (k * M) + k := by
  induction S using Finset.induction_on_max generalizing k M with
  | empty =>
    rw [Finset.sum_empty]
    nlinarith [Nat.mul_le_mul_left k hM]
  | insert x S hmax ih =>
    have hx : x ∉ S := fun h => (Nat.lt_irrefl x) (hmax x h)
    have hxM := hs x (Finset.mem_insert_self x S)
    rw [Finset.card_insert_of_notMem hx] at hc
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    have h : ∀ y ∈ S, y ≤ M := fun y hy => Nat.le_of_lt_succ ((hmax y hy).trans_le hxM)
    rw [Finset.sum_insert hx]
    nlinarith only [ih (by omega : S.card ≤ k) (by omega) h, hxM]

/-- The first possible term above D is D+1, and each succeeding term
raises the lower bound by at least one. -/
private theorem band_sum_lower {S : Finset ℕ} {D : ℕ} (hs : ∀ x ∈ S, D < x) :
    S.card * (2 * D + S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  induction S using Finset.induction_on_min generalizing D with
  | empty => simp
  | insert x S hmin ih =>
    have hx : x ∉ S := fun h => (Nat.lt_irrefl x) (hmin x h)
    have hD := hs x (Finset.mem_insert_self x S)
    rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx]
    nlinarith [ih hmin, Nat.mul_le_mul_left S.card hD]

/-- At most k top terms leave room for the full low interval. At least
k+1 top terms exceed the target without any low terms. -/
theorem band_witness_avoids {k n M u L : ℕ} (hk : 2 ≤ k) (hn : n = (k + 1) * u)
    (hM : k ≤ M) (hkm : k * M ≤ n)
    (htri : L * (L + 1) / 2 < n - k * M + (k - 1) * k / 2) :
    Avoids (Finset.Icc 1 L ∪ Finset.Ioc (u - (k + 1) / 2) M) n := by
  let D := u - (k + 1) / 2
  intro S hS hsum
  let E := S.filter (· ≤ L)
  let H := S.filter (fun x => ¬ x ≤ L)
  have hsplit : (∑ x ∈ E, x) + (∑ x ∈ H, x) = n :=
    (Finset.sum_filter_add_sum_filter_not S (· ≤ L) (fun x => x)).trans hsum
  have hb (x : ℕ) (hx : x ∈ H) : D < x ∧ x ≤ M := by
    obtain ⟨hmem, hhigh⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp (Finset.mem_powerset.mp hS hmem) with hlo | hhi
    · exact (hhigh (Finset.mem_Icc.mp hlo).2).elim
    · exact Finset.mem_Ioc.mp hhi
  by_cases hcard : H.card ≤ k
  · have hlow : E ⊆ Finset.range (L + 1) := fun _ hx =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
    have hle := Finset.sum_le_sum_of_subset (f := fun x => x) hlow
    rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm] at hle
    have htop := band_sum_upper hcard hM (fun x hx => (hb x hx).2)
    have hmul : (k - 1) * k + k = k * k := by
      rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
    omega
  · have hstep : (k + 1) * (2 * D + (k + 1) + 1) ≤ H.card * (2 * D + H.card + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hbot := hstep.trans (band_sum_lower (fun x hx => (hb x hx).1))
    have hhigh : 2 * u < 2 * D + (k + 1) + 1 := by unfold D; omega
    nlinarith only [Nat.mul_lt_mul_of_pos_left hhigh (Nat.succ_pos k), hn, hbot, hsplit,
      Nat.zero_le (∑ x ∈ E, x)]

/-- The two intervals are disjoint when the low interval ends at or
below the threshold of the high interval. -/
theorem band_lower {k n M u L : ℕ} (hk : 2 ≤ k) (hn : n = (k + 1) * u)
    (hM : k ≤ M) (hu : u ≤ M) (hkm : k * M ≤ n) (hL : L ≤ u - (k + 1) / 2)
    (htri : L * (L + 1) / 2 < n - k * M + (k - 1) * k / 2) :
    M - (u - (k + 1) / 2) + L ≤ intervalMaximumSize M n := by
  let D := u - (k + 1) / 2
  have hd : Disjoint (Finset.Icc 1 L) (Finset.Ioc D M) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_Ioc.mp hy).1.not_ge ((Finset.mem_Icc.mp hx).2.trans hL)
  have hsub : Finset.Icc 1 L ∪ Finset.Ioc D M ⊆ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have := Finset.mem_Icc.mp h
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    · have := Finset.mem_Ioc.mp h
      exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have h := le_intervalMaximumSize hsub (band_witness_avoids hk hn hM hkm htri)
  rw [Finset.card_union_of_disjoint hd, Nat.card_Icc, Nat.card_Ioc] at h
  unfold D at h
  omega

end Erdos361.Reciprocal
