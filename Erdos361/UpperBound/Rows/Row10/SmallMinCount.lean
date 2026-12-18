module

public import Erdos361.UpperBound.Rows.Row10.SmallMinPair
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform finite reverse-window counting at a small minimum -/

@[expose] public section

namespace Erdos361.Row10

/-- Sum the exact width-`x` windows upwards from a remainder with empty positive prefix. -/
private theorem sum_full_windows {S : AddSubmonoid ℕ} {x r : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hr : semigroupPrefixCard S r = 0) (k : ℕ) :
    ∑ i ∈ Finset.range k, (rowResidues S x (r + (i + 1) * x)).card =
      semigroupPrefixCard S (r + k * x) := by
  induction k with
  | zero => simp [hr]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Shared.card_rowResidues_add (T := r + (k + 1) * x) hxS hx
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_sub_cancel, ite_eq_right (by omega), Nat.add_zero] at h
    simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (semigroupPrefixCard S _)] using h

/-- Count the reverse indices whose two cutoffs both exceed the shorter-slot gate.
This works for an arbitrary finite number of windows and includes the central slot. -/
private theorem exceptional_length {r x k D T : ℕ} (hr : r < x) (hT : r + k * x = T)
    (hD : D ≤ T) (t : ℕ → ℕ) (ht : ∀ i, t i = r + (i + 1) * x) :
    let E := (Finset.range k).filter (fun i => D + x < 2 * min (t i) (t (k - 1 - i)))
    (E.card : ℝ) * x ≤ (T : ℝ) - D + 2*x := by
  intro E
  by_cases hE : E.Nonempty
  · let j := E.min' hE
    have hj : j ∈ E := E.min'_mem hE
    have hjk : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hrev {i : ℕ} (hi : i ∈ E) : k - 1 - i ∈ E := by
      obtain ⟨hi', hcut⟩ := Finset.mem_filter.mp hi
      have hik := Finset.mem_range.mp hi'
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rwa [show k - 1 - (k - 1 - i) = i by omega, min_comm]
    have hj2 : 2*j ≤ k := by
      have : j ≤ k - 1 - j := E.min'_le _ (hrev hj)
      omega
    have hsub : E ⊆ Finset.Ico j (k - j) := by
      intro i hi
      have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hji : j ≤ k - 1 - i := E.min'_le _ (hrev hi)
      exact Finset.mem_Ico.mpr ⟨E.min'_le _ hi, by omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hcard' : (E.card : ℝ) + 2*j ≤ k := by
      exact_mod_cast (show E.card + 2*j ≤ k by omega)
    have hcut : D + x < 2 * (r + (j + 1) * x) := by
      rw [← ht]
      exact (Finset.mem_filter.mp hj).2.trans_le (Nat.mul_le_mul_left 2 (min_le_left ..))
    have hcut' : (D : ℝ) + x < 2 * (r + ((j : ℝ) + 1) * x) := by exact_mod_cast hcut
    have hT' : (r : ℝ) + k*x = T := by exact_mod_cast hT
    have hr' : (r : ℝ) < x := by exact_mod_cast hr
    nlinarith [mul_le_mul_of_nonneg_right hcard' (Nat.cast_nonneg (α := ℝ) x)]
  · have hD' : (D : ℝ) ≤ T := by exact_mod_cast hD
    simp only [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty, Nat.cast_zero, zero_mul]
    linarith [Nat.cast_nonneg (α := ℝ) x]

/-- The finite reverse-window bound below an integer cutoff. It is uniform in the
positive period, including periods which stay bounded as the omitted target grows. -/
theorem smallMin_finite_count {S : AddSubmonoid ℕ} {n x T D : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hmin : x = leastPositive S) (hn : n ∉ S) (hn6 : 6 ∣ n)
    (hD : D ≤ T) (hbudget : 2*T + 3*x < n)
    (h5 : ¬ FiniteConductor S 5 T) (h7 : ¬ FiniteConductor S 7 D)
    (h9 : ¬ FiniteConductor S 9 D) :
    (semigroupPrefixCard S T : ℝ) ≤ 3*(T : ℝ)/11 + ((T : ℝ)-D+2*x)/77 := by
  classical
  let r := T % x
  let k := T / x
  let t (i : ℕ) := r + (i + 1)*x
  let f (i : ℕ) : ℝ := (rowResidues S x (t i)).card
  let E := (Finset.range k).filter (fun i => D + x < 2 * min (t i) (t (k - 1 - i)))
  have hr : r < x := Nat.mod_lt _ hx
  have hT : r + k*x = T := by simpa only [r, k, Nat.mul_comm] using Nat.mod_add_div T x
  have hzero : semigroupPrefixCard S r = 0 := by
    by_contra h
    have hle := (Shared.leastPositive_le_of_semigroupPrefixCard_pos (Nat.pos_of_ne_zero h)).2
    omega
  have hsum : ∑ i ∈ Finset.range k, f i = (semigroupPrefixCard S T : ℝ) := by
    rw [← hT]
    dsimp only [f, t]
    exact_mod_cast sum_full_windows hxS hx hzero k
  have hpoint (i : ℕ) (hi : i ∈ Finset.range k) :
      f i + f (k - 1 - i) ≤ 6*(x : ℝ)/11 + if i ∈ E then 2*(x : ℝ)/77 else 0 := by
    let j := k - 1 - i
    have hi' := Finset.mem_range.mp hi
    have hij : i + j + 1 = k := by dsimp [j]; omega
    have htsum : t i + t j = T + x + r := by
      dsimp [t]
      rw [← hT, ← hij]
      ring
    have hslots : 2*(min (t i) (t j) + max (t i) (t j)) + 1 ≤ n + x := by
      rw [min_add_max, htsum]
      omega
    have hcut5 : min (t i) (t j) = max (t i) (t j) ∨ 2*min (t i) (t j) ≤ T + x := by
      by_cases hij' : i = j
      · simp [hij']
      · right
        rcases lt_or_gt_of_ne hij' with h | h
        · have hgap : t i + x ≤ t j := by
            have hh := Nat.mul_le_mul_right x (show i + 1 + 1 ≤ j + 1 by omega)
            dsimp [t]
            simpa only [Nat.succ_mul, Nat.add_assoc] using Nat.add_le_add_left hh r
          omega
        · have hgap : t j + x ≤ t i := by
            have hh := Nat.mul_le_mul_right x (show j + 1 + 1 ≤ i + 1 by omega)
            dsimp [t]
            simpa only [Nat.succ_mul, Nat.add_assoc] using Nat.add_le_add_left hh r
          omega
    have h := smallMin_pair_caps hxS hx hn hn6 (min_le_max : min (t i) (t j) ≤ max (t i) (t j))
      hslots hcut5 h5 h7 h9
    have heq : ((rowResidues S x (min (t i) (t j))).card : ℝ) +
        (rowResidues S x (max (t i) (t j))).card = f i + f j := by
      rcases le_total (t i) (t j) with ht | ht
      · simp [min_eq_left ht, max_eq_right ht, f]
      · simp [min_eq_right ht, max_eq_left ht, f, add_comm]
    simp only [heq] at h
    change f i + f j ≤ _
    by_cases hiE : i ∈ E
    · rw [ite_eq_left hiE]
      linarith [h.1]
    · rw [ite_eq_right hiE, add_zero]
      apply h.2
      by_contra! hgt
      exact hiE (Finset.mem_filter.mpr ⟨hi, hgt⟩)
  have htotal := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect, hsum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_filter] at htotal
  have hfilter : (Finset.range k).filter (· ∈ E) = E := by
    ext i
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => (Finset.mem_filter.mp h).1
  rw [hfilter, Finset.sum_const, nsmul_eq_mul] at htotal
  have hlen := exceptional_length hr hT hD t (fun _ => rfl)
  change (E.card : ℝ)*x ≤ (T : ℝ)-D+2*x at hlen
  have hT' : (r : ℝ) + k*x = T := by exact_mod_cast hT
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

end Erdos361.Row10
