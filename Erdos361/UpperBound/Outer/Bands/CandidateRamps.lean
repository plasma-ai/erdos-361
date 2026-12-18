module

public import Erdos361.UpperBound.Outer.Bands.CandidateBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Large-order ramp comparisons -/

@[expose] public section

namespace Erdos361

/-- Refining a uniform ramp grid from `d` to `d + 1` points decreases its average. -/
theorem primeRampScore_succ_le {d : ℕ} (hd : 2 ≤ d) (s : ℝ) :
    primeRampScore (d + 1) s ≤ primeRampScore d s := by
  have hdR : (0 : ℝ) < d := by positivity
  have hpR : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let f (j : ℕ) := max 0 (s - (j : ℝ) / ((d : ℝ) - 1))
  let g (j : ℕ) := max 0 (s - (j : ℝ) / d)
  let w (j : ℕ) := ((d : ℝ) - j) * f j
  have hw0 : w 0 = (d : ℝ) * g 0 := by simp [w, f, g]
  have hwd : w d = 0 := by simp [w]
  have hstep (j : ℕ) (hj : j ∈ Finset.range d) :
      (d : ℝ) * g (j + 1) ≤ ((j + 1 : ℕ) : ℝ) * f j + w (j + 1) := by
    have hjR : ((j + 1 : ℕ) : ℝ) ≤ d := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hcoef : 0 ≤ (d : ℝ) - ((j + 1 : ℕ) : ℝ) := sub_nonneg.mpr hjR
    unfold g
    rw [mul_max_of_nonneg _ _ hdR.le, mul_zero]
    apply max_le
    · dsimp [w, f]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
        (mul_nonneg hcoef (le_max_left _ _))
    · have h₁ := mul_le_mul_of_nonneg_left (le_max_right 0 (s - (j : ℝ) / ((d : ℝ) - 1)))
        (show 0 ≤ ((j + 1 : ℕ) : ℝ) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left
        (le_max_right 0 (s - ((j + 1 : ℕ) : ℝ) / ((d : ℝ) - 1))) hcoef
      have hmean : (d : ℝ) * (s - ((j + 1 : ℕ) : ℝ) / d) =
          ((j + 1 : ℕ) : ℝ) * (s - (j : ℝ) / ((d : ℝ) - 1)) +
          ((d : ℝ) - ((j + 1 : ℕ) : ℝ)) * (s - ((j + 1 : ℕ) : ℝ) / ((d : ℝ) - 1)) := by
        push_cast
        field_simp
        ring
      rw [hmean]
      exact add_le_add h₁ h₂
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hshift : (∑ j ∈ Finset.range d, w (j + 1)) + w 0 = ∑ j ∈ Finset.range d, w j := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, hwd, add_zero]
  have hsum' : (d : ℝ) * (∑ j ∈ Finset.range (d + 1), g j) ≤
      ((d : ℝ) + 1) * ∑ j ∈ Finset.range d, f j := by
    rw [Finset.sum_range_succ', mul_add, ← hw0]
    refine (add_le_add hsum (le_refl _)).trans_eq ?_
    rw [add_assoc, hshift, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [w]
    push_cast
    ring
  unfold primeRampScore
  rw [Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  apply (div_le_div_iff₀ (by positivity) hdR).mpr
  rw [Nat.cast_add, Nat.cast_one, mul_comm _ (d : ℝ), mul_comm _ ((d : ℝ) + 1)]
  exact hsum'

/-- The unit ramp is antitone in its order from order two onward. -/
theorem primeRampScore_le_of_order_le {a d : ℕ} (ha : 2 ≤ a) (had : a ≤ d) (s : ℝ) :
    primeRampScore d s ≤ primeRampScore a s :=
  antitoneOn_nat_Ici_of_succ_le (f := fun j => primeRampScore j s) (k := 2)
    (fun _ h => primeRampScore_succ_le h s)
    ha (ha.trans had) had

/-- Increasing the cutoff increases the ramp by at most the change of cutoff. -/
theorem primeRampScore_cutoff_bounds {d : ℕ} (hd : 0 < d) {s t : ℝ} (hst : s ≤ t) :
    primeRampScore d s ≤ primeRampScore d t ∧
      primeRampScore d t ≤ primeRampScore d s + (t - s) := by
  have hdR : (0 : ℝ) < d := by positivity
  unfold primeRampScore
  constructor
  · apply div_le_div_of_nonneg_right _ hdR.le
    exact Finset.sum_le_sum fun _ _ => max_le_max le_rfl (by linarith)
  · rw [add_comm (_ / _) (t - s), add_div_eq_mul_add_div _ _ hdR.ne',
      div_le_div_iff_of_pos_right hdR, mul_comm (t - s), add_comm]
    have hconst : (d : ℝ) * (t - s) = ∑ _ ∈ Finset.range d, (t - s) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    apply max_le
    · have := le_max_left 0 (s - (j : ℝ) / (d - 1 : ℕ))
      linarith
    · have := le_max_right 0 (s - (j : ℝ) / (d - 1 : ℕ))
      linarith

/-- A unit ramp with only its first two terms potentially positive. -/
theorem primeRampScore_eq_two_terms {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ 2 / ((d - 1 : ℕ) : ℝ)) :
    primeRampScore d s = (s + max 0 (s - 1 / ((d - 1 : ℕ) : ℝ))) / d := by
  let f (j : ℕ) := max 0 (s - (j : ℝ) / (d - 1 : ℕ))
  have hsum : ∑ j ∈ Finset.range d, f j = ∑ j ∈ Finset.range 2, f j := by
    refine (Finset.sum_subset (Finset.range_mono hd) fun j _ hj => ?_).symm
    have hjR : (2 : ℝ) ≤ j := by
      rw [Finset.mem_range, not_lt] at hj
      exact_mod_cast hj
    have hle : s ≤ (j : ℝ) / (d - 1 : ℕ) := hs'.trans
      (div_le_div_of_nonneg_right hjR (Nat.cast_nonneg _))
    exact max_eq_left (sub_nonpos.mpr hle)
  unfold primeRampScore
  change (∑ j ∈ Finset.range d, f j) / d = _
  rw [hsum]
  simp [Finset.sum_range_succ, f, hs]

/-- The first two terms give a lower bound for any unit ramp of order at least two. -/
theorem two_terms_le_primeRampScore {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    (s + max 0 (s - 1 / ((d - 1 : ℕ) : ℝ))) / d ≤ primeRampScore d s := by
  let f (j : ℕ) := max 0 (s - (j : ℝ) / (d - 1 : ℕ))
  have hsum : ∑ j ∈ Finset.range 2, f j ≤ ∑ j ∈ Finset.range d, f j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd) fun _ _ _ => le_max_left _ _
  unfold primeRampScore
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  simpa [Finset.sum_range_succ, f, hs] using hsum

/-- A unit ramp below the plateau at the join stays below the band base at every cutoff. -/
theorem primeRampScore_le_bandBase_of_join {k d : ℕ} (hd : 0 < d) {s : ℝ}
    (hjoin : primeRampScore d (((k : ℝ) + 3) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤
      1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) :
    primeRampScore d s ≤ bandBase k s := by
  set P := ((k : ℝ) + 1) * ((k : ℝ) + 2)
  set t := ((k : ℝ) + 3) / P
  have ht : t = 1 / P + 1 / ((k : ℝ) + 1) := by
    simp only [t, P]
    field_simp
    ring
  rcases le_total s t with h | h
  · exact ((primeRampScore_cutoff_bounds hd h).1.trans hjoin).trans (le_max_left _ _)
  · refine (primeRampScore_cutoff_bounds hd h).2.trans (le_trans ?_ (le_max_right _ _))
    linarith

/-- At orders at least `2k - 2`, a unit ramp is dominated by the base for `k ≥ 11`. -/
theorem primeRampScore_le_bandBase_of_large_order {k d : ℕ} (hk : 11 ≤ k)
    (hd : 2 * k - 2 ≤ d) (s : ℝ) : primeRampScore d s ≤ bandBase k s := by
  let q := 2 * k - 2
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hqd : q ≤ d := hd
  refine (primeRampScore_le_of_order_le hq hqd s).trans ?_
  apply primeRampScore_le_bandBase_of_join (by omega)
  have hkR : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hqR : (q : ℝ) = 2 * k - 2 := by
    simp [q, Nat.cast_sub (by omega : 2 ≤ 2 * k)]
  have hpR : ((q - 1 : ℕ) : ℝ) = 2 * k - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, hqR]
    ring
  let P := ((k : ℝ) + 1) * ((k : ℝ) + 2)
  have hP : 0 < P := by positivity
  have hpos : (0 : ℝ) < (2 * (k : ℝ) - 3) := by linarith
  have hqpos : (0 : ℝ) < (2 * (k : ℝ) - 2) := by linarith
  change primeRampScore q (((k : ℝ) + 3) / P) ≤ 1 / P
  have hleft : 1 / (2 * (k : ℝ) - 3) ≤ (((k : ℝ) + 3) / P) := by
    rw [div_le_div_iff₀ hpos hP]
    dsimp [P]
    nlinarith [sq_nonneg ((k : ℝ) - 11)]
  have hright : (((k : ℝ) + 3) / P) ≤ 2 / (2 * (k : ℝ) - 3) := by
    rw [div_le_div_iff₀ hP hpos]
    dsimp [P]
    nlinarith
  rw [primeRampScore_eq_two_terms hq (by positivity) (by rwa [hpR]), hpR,
    max_eq_right (sub_nonneg.mpr hleft), hqR, div_le_iff₀ hqpos]
  have hgap : (8 : ℝ) / P ≤ 1 / (2 * (k : ℝ) - 3) := by
    rw [div_le_div_iff₀ hP hpos]
    dsimp [P]
    nlinarith [sq_nonneg ((k : ℝ) - 11)]
  have hdiff : 2 * (((k : ℝ) + 3) / P) - (1 / P) * (2 * (k : ℝ) - 2) = 8 / P := by
    ring
  linarith

/-- At order `19` and above the unit ramp is dominated by the base of band ten. -/
theorem primeRampScore_le_bandBase_of_ten {d : ℕ} (hd : 19 ≤ d) (s : ℝ) :
    primeRampScore d s ≤ bandBase 10 s := by
  refine (primeRampScore_le_of_order_le (by omega) hd s).trans ?_
  apply primeRampScore_le_bandBase_of_join (by omega)
  rw [primeRampScore_eq_two_terms (by omega) (by positivity) (by norm_num)]
  norm_num

end Erdos361
