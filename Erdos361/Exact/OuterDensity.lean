module

public import Erdos361.Reciprocal.Lower
public import Mathlib.Order.Filter.AtTopBot.Basic
import Erdos361.Exact.MonoidCore
import Erdos361.Exact.OuterCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Density of multiples in a large avoiding set

A fixed positive margin below the critical ratio absorbs the loss in
the monoid core and the rounding in Lev's lower endpoint. The bound is
uniform in the integer endpoint and the choice of the avoiding set.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem core_room {q N m : ℕ} (hq : 2 ≤ q)
    (hroom : q * (q + 1) * (N / q - m + 3) ≤ N) :
    2 ≤ m ∧ N < (q + 1) * (m - 1) := by
  have hq0 : 0 < q := by omega
  have h : (q + 1) * (N / q - m + 3) ≤ N / q := by
    apply (Nat.le_div_iff_mul_le hq0).mpr
    rwa [Nat.mul_comm, ← Nat.mul_assoc]
  rw [Nat.succ_mul, Nat.mul_add] at h
  have hm : 2 ≤ m := by omega
  refine ⟨hm, ?_⟩
  have hbound : q * (N / q - m + 2) ≤ m - 1 := by
    rw [Nat.mul_add]
    omega
  calc
    N < q * (N / q + 1) := by
      rw [Nat.mul_succ]
      have := Nat.mod_lt N hq0
      have := Nat.mod_add_div N q
      omega
    _ ≤ q * ((m - 1) + (N / q - m + 2)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (q + 1) * (m - 1) := by
      rw [Nat.mul_add, Nat.succ_mul]
      exact Nat.add_le_add_left hbound _

/-- For any fixed L, all sufficiently large targets force the number
of missing q-multiples plus one to be at most n/L. -/
theorem outer_density {q k L : ℕ} (hq : 2 ≤ q) (hk : 0 < k) (hL : 0 < L) :
    ∀ᶠ n in atTop, q = leastNondivisor n → ∀ N : ℕ, n ≤ k * N →
      (q - 1) * N + n / k ≤ n → ∀ A ⊆ Finset.Icc 1 N, Avoids A n →
      N / q ≤ A.card → L * ((multiplesInInterval N q \ A).card + 1) ≤ n := by
  let D := max L (k * (q * (q + 1)))
  have hD : 0 < D := hL.trans_le (le_max_left ..)
  obtain ⟨R, hcore⟩ := exists_monoid_core (1 / (2 * (D : ℝ))) (by positivity)
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (6 * D)] with n hn hbig
  intro heq N hlo hhi A hA ha hsize
  have hq0 : 0 < q := by omega
  have hN : N ≤ n :=
    (Nat.le_mul_of_pos_left N (show 0 < q - 1 by omega)).trans (Nat.le_of_add_right_le hhi)
  obtain ⟨S, G, hS, hGA, hGS, hcount⟩ := hcore n hn N hN A hA ha
  have hloss : D * (N / q - G.card + 3) ≤ n := by
    have hbound : ((A.card : ℝ) - G.card) * (2 * D) ≤ n := by
      rw [div_mul_eq_mul_div, one_mul] at hcount
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * D)).mp (by linarith)
    rw [← Nat.cast_sub (Finset.card_le_card hGA)] at hbound
    have hcost : (A.card - G.card) * (2 * D) ≤ n := by exact_mod_cast hbound
    apply le_trans (Nat.mul_le_mul_left D (Nat.add_le_add_right (Nat.sub_le_sub_right hsize _) 3))
    linarith only [hcost, hbig]
  have hbudget : q * (q + 1) * (N / q - G.card + 3) ≤ n / k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.mul_comm, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (le_max_right _ _)).trans hloss
  have hprefix : n / k ≤ N := Nat.le_of_mul_le_mul_left ((Nat.mul_div_le n k).trans hlo) hk
  obtain ⟨hcard, hdense⟩ := core_room hq (hbudget.trans hprefix)
  have hdiv := outer_core heq (hGA.trans hA) hGS hS hcard hdense
    ((Nat.add_le_add_left hbudget _).trans hhi)
  have hsub : G ⊆ multiplesInInterval N q := by
    intro x hx
    obtain ⟨hxl, hxr⟩ := Finset.mem_Icc.mp (hA (hGA hx))
    exact Finset.mem_image.mpr ⟨x / q, Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hxl (hdiv x hx)) hq0, Nat.div_le_div_right hxr⟩,
      Nat.mul_div_cancel' (hdiv x hx)⟩
  have holes := Finset.card_le_card
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl (multiplesInInterval N q)) hGA)
  rw [Finset.card_sdiff_of_subset hsub, multiplesInInterval_card N hq0] at holes
  exact (Nat.mul_le_mul (le_max_left ..) (by omega)).trans hloss

end Erdos361.Reciprocal
