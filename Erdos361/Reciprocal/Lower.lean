module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos361.Reciprocal

/-- The positive multiples of `d` up to `E`. -/
def multiplesInInterval (E d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (E / d)).image (d * ·)

theorem multiplesInInterval_subset (E : ℕ) {d : ℕ} (hd : 0 < d) :
    multiplesInInterval E d ⊆ Finset.Icc 1 E := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hd (by omega), ?_⟩
  exact (mul_comm i d) ▸ (Nat.le_div_iff_mul_le hd).mp hhi

theorem multiplesInInterval_avoids (E : ℕ) {d n : ℕ} (hd : ¬ d ∣ n) :
    Avoids (multiplesInInterval E d) n := by
  intro B hB hsum
  apply hd
  rw [← hsum]
  apply Finset.dvd_sum
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hB hx)
  exact dvd_mul_right d i

theorem multiplesInInterval_card (E : ℕ) {d : ℕ} (hd : 0 < d) :
    (multiplesInInterval E d).card = E / d := by
  unfold multiplesInInterval
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => d * i) by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hd h), Nat.card_Icc]
  simp

/-- The integer points strictly between `n / (k + 1)` and `n / k` for positive `k` and `n`. -/
def strictReciprocalBand (k n : ℕ) : Finset ℕ :=
  Finset.Icc (n / (k + 1) + 1) ((n - 1) / k)

theorem strictReciprocalBand_subset (k n : ℕ) :
    strictReciprocalBand k n ⊆ Finset.Icc 1 ((n - 1) / k) := by
  intro x hx
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx
  exact Finset.mem_Icc.mpr ⟨(Nat.succ_le_succ (Nat.zero_le _)).trans hlo, hhi⟩

/-- At most `k` terms from the band have sum below `n`, and at least `k + 1`
terms have sum above `n`. -/
theorem strictReciprocalBand_avoids {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Avoids (strictReciprocalBand k n) n := by
  intro B hB hsum
  have hbounds (x : ℕ) (hx : x ∈ B) : n / (k + 1) < x ∧ x ≤ (n - 1) / k :=
    Finset.mem_Icc.mp (Finset.mem_powerset.mp hB hx)
  by_cases hcard : B.card ≤ k
  · have hle : n * k ≤ k * (n - 1) := calc
      n * k = ∑ x ∈ B, x * k := by rw [← Finset.sum_mul B (fun x => x) k, hsum]
      _ ≤ ∑ _x ∈ B, (n - 1) := Finset.sum_le_sum fun x hx =>
        (Nat.le_div_iff_mul_le hk).mp (hbounds x hx).2
      _ = B.card * (n - 1) := by simp
      _ ≤ k * (n - 1) := Nat.mul_le_mul_right _ hcard
    have hlt : k * (n - 1) < n * k := by
      rw [Nat.mul_comm n k]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hk
    exact (not_lt_of_ge hle) hlt
  · have hle : (k + 1) * (n + 1) ≤ n * (k + 1) := calc
      (k + 1) * (n + 1) ≤ B.card * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _x ∈ B, (n + 1) := by simp
      _ ≤ ∑ x ∈ B, x * (k + 1) := Finset.sum_le_sum fun x hx =>
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp (hbounds x hx).1
      _ = n * (k + 1) := by rw [← Finset.sum_mul B (fun x => x) (k + 1), hsum]
    have hlt : n * (k + 1) < (k + 1) * (n + 1) := by
      rw [Nat.mul_comm n (k + 1)]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) (Nat.succ_pos k)
    exact (not_lt_of_ge hle) hlt

theorem strictReciprocalBand_card (k n : ℕ) :
    (strictReciprocalBand k n).card = (n - 1) / k - n / (k + 1) := by
  unfold strictReciprocalBand
  rw [Nat.card_Icc]
  omega

/-- Every set in the strict interval is eligible for the inclusive maximum. -/
theorem strictMaximumSize_le_maximumSize (k n : ℕ) :
    strictMaximumSize k n ≤ maximumSize (1 / (k : ℚ)) n := by
  rw [maximumSize_eq_intervalMaximumSize, strictMaximumSize_eq_intervalMaximumSize]
  apply intervalMaximumSize_le
  intro A hA havoid
  refine le_intervalMaximumSize ?_ havoid
  intro x hx
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA hx)
  exact Finset.mem_Icc.mpr ⟨hlo, hhi.trans (Nat.div_le_div_right (Nat.sub_le n 1))⟩

private theorem reciprocalEndpoints_le_add_one (k n : ℕ) : n / k ≤ (n - 1) / k + 1 := by
  by_cases hk : k = 0
  · simp [hk]
  by_contra! h
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hle : ((n - 1) / k + 2) * k ≤ n := (Nat.le_div_iff_mul_le hkpos).mp (by omega)
  have hlt : n - 1 < ((n - 1) / k + 1) * k :=
    (Nat.div_lt_iff_lt_mul hkpos).mp (Nat.lt_succ_self _)
  have hsucc : ((n - 1) / k + 1) * k < ((n - 1) / k + 2) * k :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hkpos
  omega

/-- The inclusive endpoint contributes at most one member to the maximum. -/
theorem maximumSize_le_strictMaximumSize_add_one (k n : ℕ) :
    maximumSize (1 / (k : ℚ)) n ≤ strictMaximumSize k n + 1 := by
  rw [maximumSize_eq_intervalMaximumSize, strictMaximumSize_eq_intervalMaximumSize]
  apply intervalMaximumSize_le
  intro A hA havoid
  let E := (n - 1) / k
  have hsub : A.erase (E + 1) ⊆ Finset.Icc 1 E := by
    intro x hx
    obtain ⟨hne, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hA hxA)
    have hlimit : n / k ≤ E + 1 := reciprocalEndpoints_le_add_one k n
    exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
  have hmax := le_intervalMaximumSize hsub (show Avoids (A.erase (E + 1)) n from by
    intro B hB
    exact havoid B (Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hB).trans (Finset.erase_subset _ _))))
  have hcard := Finset.pred_card_le_card_erase (s := A) (a := E + 1)
  change (A.erase (E + 1)).card ≤ intervalMaximumSize ((n - 1) / k) n at hmax
  omega

/-- The two constructions give the reciprocal coefficient with a loss of at most two elements. -/
theorem strict_reciprocal_lower_bound {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    reciprocalCoefficient k n * (n : ℚ) - 2 ≤ (strictMaximumSize k n : ℚ) := by
  have hnsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  by_cases hq : leastNondivisor n ≤ k
  · let d := leastNondivisor n
    have hd : 0 < d := (by decide : 0 < 2).trans_le (two_le_leastNondivisor n)
    have hcard : ((n - 1) / (k * d)) ≤ strictMaximumSize k n := by
      have h := le_intervalMaximumSize (multiplesInInterval_subset ((n - 1) / k) hd)
        (multiplesInInterval_avoids ((n - 1) / k) (leastNondivisor_not_dvd hn))
      rwa [multiplesInInterval_card _ hd, Nat.div_div_eq_div_mul] at h
    have hmax : (((n - 1) / (k * d) : ℕ) : ℚ) ≤ strictMaximumSize k n := by exact_mod_cast hcard
    have hfloor := Nat.lt_floor_add_one (((n - 1 : ℕ) : ℚ) / (k * d : ℕ))
    rw [Nat.floor_div_eq_div, hnsub, Nat.cast_mul, sub_div] at hfloor
    have hdenom : (1 : ℚ) ≤ (k : ℚ) * (d : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hk hd)
    have hunit : (1 : ℚ) / ((k : ℚ) * d) ≤ 1 :=
      (div_le_iff₀ (by linarith)).mpr (by rwa [one_mul])
    rw [reciprocalCoefficient, min_eq_left (hq.trans (Nat.le_succ k)), div_mul_eq_mul_div, one_mul]
    linarith
  · have hq' : k + 1 ≤ leastNondivisor n := by omega
    have hcard := le_intervalMaximumSize (strictReciprocalBand_subset k n)
      (strictReciprocalBand_avoids hk hn)
    rw [strictReciprocalBand_card] at hcard
    change (n - 1) / k - n / (k + 1) ≤ strictMaximumSize k n at hcard
    have hcount : (n - 1) / k ≤ strictMaximumSize k n + n / (k + 1) := by omega
    have hmax : (((n - 1) / k : ℕ) : ℚ) ≤ strictMaximumSize k n + ((n / (k + 1) : ℕ) : ℚ) := by
      exact_mod_cast hcount
    have hfloor := Nat.lt_floor_add_one (((n - 1 : ℕ) : ℚ) / k)
    rw [Nat.floor_div_eq_div, hnsub, sub_div] at hfloor
    have hlow : (((n / (k + 1) : ℕ) : ℚ)) ≤ (n : ℚ) / ((k : ℚ) + 1) := by
      rw [← Nat.floor_div_eq_div (K := ℚ) n (k + 1), Nat.cast_add, Nat.cast_one]
      exact Nat.floor_le (by positivity)
    have hkq : (0 : ℚ) < k := by exact_mod_cast hk
    have hunit : (1 : ℚ) / k ≤ 1 :=
      (div_le_iff₀ hkq).mpr (by simpa using (Nat.cast_le.mpr (Nat.succ_le_of_lt hk) : (1 : ℚ) ≤ k))
    have hgap : reciprocalCoefficient k n * (n : ℚ) = (n : ℚ) / k - n / ((k : ℚ) + 1) := by
      rw [reciprocalCoefficient, min_eq_right hq', Nat.cast_add, Nat.cast_one]
      have hkp : (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hkq.ne', hkp]
      ring
    linarith

/-- Eventually the strict normalized maximum is at least the reciprocal coefficient
minus any positive tolerance. -/
theorem strict_reciprocal_leading_term_lower (k : ℕ) (ε : ℚ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      reciprocalCoefficient k n - ε ≤ (strictMaximumSize k n : ℚ) / n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hpos : 0 < N := by
    exact_mod_cast (div_pos (show (0 : ℚ) < 2 by decide) hε).trans hN
  refine ⟨N, hpos, ?_⟩
  intro n hn
  have hnpos := hpos.trans_le hn
  have hnq : (0 : ℚ) < n := by exact_mod_cast hnpos
  have hlarge : (2 : ℚ) ≤ (n : ℚ) * ε :=
    (div_le_iff₀ hε).mp (hN.le.trans (by exact_mod_cast hn))
  apply (le_div_iff₀ hnq).mpr
  rw [sub_mul]
  linarith [strict_reciprocal_lower_bound hk hnpos]

/-- Eventually the inclusive normalized maximum is at least the reciprocal coefficient
minus any positive tolerance. -/
theorem reciprocal_leading_term_lower (k : ℕ) (ε : ℚ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      reciprocalCoefficient k n - ε ≤ (maximumSize (1 / (k : ℚ)) n : ℚ) / n := by
  obtain ⟨N, hpos, hN⟩ := strict_reciprocal_leading_term_lower k ε hk hε
  refine ⟨N, hpos, fun n hn => (hN n hn).trans ?_⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (strictMaximumSize_le_maximumSize k n))
    (Nat.cast_nonneg n)

end Erdos361.Reciprocal
