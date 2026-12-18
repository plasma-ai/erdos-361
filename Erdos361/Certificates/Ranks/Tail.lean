module

public import Erdos361.Certificates.Ranks.Sound
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Common projection and counting bounds for large-order rank certificates -/

@[expose] public section

namespace Erdos361.Certificates.Ranks

/-- A lower bound on the rank fraction gives a lower bound on its projection. -/
theorem projection_ge {e d j p q : ℕ} (he : 0 < e) (hq : 0 < q)
    (hj : p * e ≤ q * j) : p * d / q ≤ projection e d j := by
  apply (Nat.le_div_iff_mul_le he).mpr
  apply Nat.le_of_mul_le_mul_right _ hq
  calc p * d / q * e * q = p * d / q * q * e := Nat.mul_right_comm ..
    _ ≤ p * d * e := Nat.mul_le_mul_right e (Nat.div_mul_le_self _ _)
    _ = p * e * d := Nat.mul_right_comm ..
    _ ≤ q * j * d := Nat.mul_le_mul_right d hj
    _ = j * d * q := by ac_rfl

/-- Adding two ranks before projecting loses at most one floor unit. -/
theorem projection_add_le {e d j k : ℕ} (he : 0 < e) :
    projection e d (j + k) ≤ projection e d j + projection e d k + 1 := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul he).mpr
  have hj := Nat.mod_add_div' (j * d) e
  have hk := Nat.mod_add_div' (k * d) e
  have hj' := Nat.mod_lt (j * d) he
  have hk' := Nat.mod_lt (k * d) he
  change (j + k) * d < (j * d / e + k * d / e + 1 + 1) * e
  simp only [Nat.add_mul]
  omega

/-- Every divisor of an odd quotient is odd. -/
theorem odd_quotient {e d : ℕ} (hodd : e % 2 = 1) (hd : d ∣ e) : d % 2 = 1 := by
  have hnot : ¬2 ∣ d := fun h => by
    have := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans h hd)
    omega
  have := Nat.dvd_iff_mod_eq_zero.not.mp hnot
  omega

/-- A rank step starting at the indicated integer contributes at least its continuous width. -/
theorem sum_step_ge {u p q first : ℕ} {t a : ℝ} (ha : 0 ≤ a)
    (hfirst : 1 ≤ first) (hreach : p ≤ q * first) (ht : (first : ℝ) - 1 ≤ t) :
    ((u : ℝ) - t) * a ≤ ∑ j ∈ Finset.Icc 1 u, if p ≤ q * j then a else 0 := by
  have hsubset : Finset.Icc first u ⊆ (Finset.Icc 1 u).filter fun j => p ≤ q * j := by
    intro j hj
    have ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hfirst.trans h₁, h₂⟩,
      hreach.trans (Nat.mul_le_mul_left q h₁)⟩
  have hcount := Finset.card_le_card hsubset
  rw [Nat.card_Icc] at hcount
  have hcount' : (u : ℝ) - t ≤ ↑((Finset.Icc 1 u).filter fun j => p ≤ q * j).card := by
    by_cases h : first ≤ u + 1
    · apply le_trans _ (Nat.cast_le.mpr hcount)
      rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
      linarith
    · have h' : (u : ℝ) + 1 ≤ first := by exact_mod_cast (show u + 1 ≤ first by omega)
      have hpos : (0 : ℝ) ≤ ↑((Finset.Icc 1 u).filter fun j => p ≤ q * j).card := by positivity
      linarith
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcount' ha

/-- Reflecting a rank interval of pairs pays one budget per two ranks. -/
theorem pair_interval_charge {u m D : ℕ} {L : ℝ} {z : ℕ → ℝ}
    (hu : u ≤ m) (hD : D = m + u + 1)
    (hpair : ∀ j ∈ Finset.Ioc u m, L ≤ z j + z (D - j)) :
    ((m : ℝ) - u) * L ≤ 2 * ∑ j ∈ Finset.Ioc u m, z j := by
  have hmem (j : ℕ) (hj : j ∈ Finset.Ioc u m) : D - j ∈ Finset.Ioc u m := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ioc.mp hj
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hrefl : ∑ j ∈ Finset.Ioc u m, z (D - j) = ∑ j ∈ Finset.Ioc u m, z j := by
    refine Finset.sum_bij (fun j _ => D - j) hmem ?_ ?_ (by simp)
    · intro i hi j hj hij
      have hi' := (Finset.mem_Ioc.mp hi).2
      have hj' := (Finset.mem_Ioc.mp hj).2
      omega
    · intro j hj
      have hj' := (Finset.mem_Ioc.mp hj).2
      exact ⟨D - j, hmem j hj, by omega⟩
  have h := Finset.sum_le_sum hpair
  rw [Finset.sum_const, Finset.sum_add_distrib, hrefl, Nat.card_Ioc, nsmul_eq_mul,
    Nat.cast_sub hu] at h
  linarith

end Erdos361.Certificates.Ranks
