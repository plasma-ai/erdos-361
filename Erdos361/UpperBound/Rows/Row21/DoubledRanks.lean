module

public import Erdos361.Certificates.Row21Doubled.Ranks
public import Erdos361.UpperBound.Rows.Row21.Basic
public import Erdos361.UpperBound.Rows.Row26.GateLarge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rank comparisons for the Row 21 moving doubled gate -/

@[expose] public section

namespace Erdos361.Row21

open A15 Row26 Certificates.Row21Doubled

private theorem positive_denominator : (0 : ℝ) < denominator := by norm_num [denominator]

private theorem minimum_cast : (minimumUnits : ℝ) / denominator = 11 / 500 := by
  norm_num [minimumUnits, denominator]

private theorem pair_cast : ((wordUnits / 2 : ℕ) : ℝ) / denominator = (261 / 500) / 2 := by
  norm_num [wordUnits, denominator]

private theorem floor_le {h : ℕ} {x : ℝ} (hm : 11 / 500 ≤ x) (hh : h ≤ 19)
    (hfloor : 0 < h → (261 / 500 : ℝ) / h ≤ x) : (floorUnits h : ℝ) / denominator ≤ x := by
  by_cases hz : h = 0
  · subst h
    simpa only [floorUnits, Nat.div_zero, max_eq_left (Nat.zero_le _), minimum_cast] using hm
  have hdvd : h ∣ wordUnits := by interval_cases h <;> first | contradiction | decide +kernel
  have hdiv : ((wordUnits / h : ℕ) : ℝ) / denominator = (261 / 500 : ℝ) / h := by
    rw [Nat.cast_div hdvd (by exact_mod_cast hz)]
    norm_num [wordUnits, denominator]
    ring
  rw [floorUnits, Nat.cast_max, ← max_div_div_right positive_denominator.le, minimum_cast, hdiv]
  exact max_le hm (hfloor (Nat.pos_of_ne_zero hz))

private theorem bound_of_endpoints {s : ℝ} {e m cost : ℕ} (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 43 / 140)
    (hlow : endpoint 3 10 e m cost) (hhigh : endpoint 43 140 e m cost) :
    ((m : ℝ) + 1) * s - cost / denominator ≤ e * bound s := by
  unfold endpoint at hlow hhigh
  have hlow' : (((m + 1) * 3 * denominator * 55 : ℕ) : ℝ) ≤
      ((e * denominator * (20 * 3 - 3 * 10) + cost * 55 * 10 : ℕ) : ℝ) := by
    exact_mod_cast hlow
  have hhigh' : (((m + 1) * 43 * denominator * 55 : ℕ) : ℝ) ≤
      ((e * denominator * (20 * 43 - 3 * 140) + cost * 55 * 140 : ℕ) : ℝ) := by
    exact_mod_cast hhigh
  push_cast at hlow' hhigh'
  norm_num [denominator] at hlow' hhigh' ⊢
  unfold bound
  by_cases h : (m : ℝ) + 1 ≤ 4 / 11 * e
  · nlinarith only [hlow', mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs₀)]
  · nlinarith only [hhigh', mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hs₁)]

private theorem rank_width_of_endpoints {s : ℝ} {e m : ℕ} {first : ℕ → ℝ}
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 43 / 140) (he : e ∈ rankOrders) (hodd : Odd e)
    (hm : m ≤ (e - 1) / 2) (hmin : ∀ j ∈ Finset.Icc 1 m, (11 / 500 : ℝ) ≤ first j)
    (hword : RankCostsAt 420 (261 / 500) e m first) (hrepair : repaired e m = false) :
    (s - 11 / 500) + ∑ j ∈ Finset.Icc 1 m, (s - first j) ≤ e * bound s := by
  let r := min m ((e - 1) / 2 - m)
  have hrm : r ≤ m := min_le_left _ _
  have hsmall (j : ℕ) (hj : j ∈ Finset.Icc 1 r) :
      (floorUnits (doubledRepetitions e j) : ℝ) / denominator ≤ first j := by
    have hj' := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hrm⟩
    apply floor_le (hmin j hj') (doubledRepetitions_le e j)
    intro hpos
    exact hword.repeated hj' hpos fun d _ hd hc => doubledRepetitions_hit hodd hd hc hpos
  have hpieces := Finset.sum_le_sum hsmall
  have hpair := paired_width_sum_at (c := s) (r := r) hodd hm rfl
    (fun _ hj _ hk => hword.paired hodd hj hk)
  let cost := minimumUnits + (∑ j ∈ Finset.Icc 1 r, floorUnits (doubledRepetitions e j)) +
    (m - r) * (wordUnits / 2)
  obtain ⟨hleft, hright⟩ : endpoint 3 10 e m cost ∧ endpoint 43 140 e m cost :=
    endpoint_costs he hm hrepair
  have hend := bound_of_endpoints hs₀ hs₁ hleft hright
  have hend' : ((m : ℝ) + 1) * s -
      ((11 / 500) + (∑ j ∈ Finset.Icc 1 r, (floorUnits (doubledRepetitions e j) : ℝ) / denominator) +
        ((m - r : ℕ) : ℝ) * ((261 / 500) / 2)) ≤ e * bound s := by
    simpa only [cost, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_div, Finset.sum_div,
      mul_div_assoc, minimum_cast, pair_cast] using hend
  have hsplit : Finset.Icc 1 r ∪ Finset.Ioc r m = Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Ioc r m) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hsplit, Finset.sum_union hdisj]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel] at *
  rw [Nat.cast_sub hrm] at hpair hend'
  nlinarith only [hpieces, hpair, hend']

private theorem divisor_twentyfive {d : ℕ} (hd₁ : 1 < d) (hd : d ∣ 25) (hd420 : ¬ d ∣ 420) :
    d = 25 := by
  have hdle := Nat.le_of_dvd (by decide : 0 < 25) hd
  interval_cases d <;> norm_num [Nat.dvd_iff_mod_eq_zero] at *

private theorem divisors_twentyseven {d : ℕ} (hd₁ : 1 < d) (hd : d ∣ 27) (hd420 : ¬ d ∣ 420) :
    d = 9 ∨ d = 27 := by
  have hdle := Nat.le_of_dvd (by decide : 0 < 27) hd
  interval_cases d <;> norm_num [Nat.dvd_iff_mod_eq_zero] at *

private theorem width_twentyfive {s : ℝ} {first : ℕ → ℝ}
    (hs₀ : 3 / 10 ≤ s) (hword : RankCostsAt 420 (261 / 500) 25 6 first) :
    (s - 11 / 500) + ∑ j ∈ Finset.Icc 1 6, (s - first j) ≤ (25 : ℕ) * bound s := by
  have hrep (j k : ℕ) (hj : j ∈ Finset.Icc 1 6) (hk : 0 < k)
      (hrank : contractedRank 25 25 ≤ k * (j * 25 / 25)) : (261 / 500 : ℝ) / k ≤ first j := by
    apply hword.repeated hj hk
    intro d hd hdv hd420
    obtain rfl := divisor_twentyfive hd hdv hd420
    exact hrank
  have h1 := hrep 1 13 (by decide) (by decide) (by decide)
  have h2 := hrep 2 7 (by decide) (by decide) (by decide)
  have h3 := hrep 3 5 (by decide) (by decide) (by decide)
  have h4 := hrep 4 4 (by decide) (by decide) (by decide)
  have h5 := hrep 5 3 (by decide) (by decide) (by decide)
  have hmix := hword (![1, 6, 6]) (fun i => by fin_cases i <;> decide)
    (fun d hd hdv hd420 => by obtain rfl := divisor_twentyfive hd hdv hd420; decide)
  rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
  norm_num [bound, Fin.sum_univ_three, Finset.sum_insert] at h1 h2 h3 h4 h5 hmix ⊢
  linarith only [h1, h2, h3, h4, h5, hmix, hs₀]

private theorem width_twentyseven {s : ℝ} {first : ℕ → ℝ}
    (hs₀ : 3 / 10 ≤ s) (hmin : ∀ j ∈ Finset.Icc 1 7, (11 / 500 : ℝ) ≤ first j)
    (hword : RankCostsAt 420 (261 / 500) 27 7 first) :
    (s - 11 / 500) + ∑ j ∈ Finset.Icc 1 7, (s - first j) ≤ (27 : ℕ) * bound s := by
  have hrep (j k : ℕ) (hj : j ∈ Finset.Icc 1 7) (hk : 0 < k)
      (h₉ : contractedRank 27 9 ≤ k * (j * 9 / 27))
      (h₂₇ : contractedRank 27 27 ≤ k * (j * 27 / 27)) : (261 / 500 : ℝ) / k ≤ first j := by
    apply hword.repeated hj hk
    intro d hd hdv hd420
    rcases divisors_twentyseven hd hdv hd420 with rfl | rfl
    · exact h₉
    · exact h₂₇
  have h1 := hmin 1 (by decide)
  have h2 := hmin 2 (by decide)
  have h3 := hrep 3 5 (by decide) (by decide) (by decide) (by decide)
  have h4 := hrep 4 4 (by decide) (by decide) (by decide) (by decide)
  have h5 := hrep 5 4 (by decide) (by decide) (by decide) (by decide)
  have h7 := hrep 7 2 (by decide) (by decide) (by decide) (by decide)
  have hmix := hword (![2, 6, 6]) (fun i => by fin_cases i <;> decide)
    (fun d hd hdv hd420 => by rcases divisors_twentyseven hd hdv hd420 with rfl | rfl <;> decide)
  rw [show Finset.Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide]
  norm_num [bound, Fin.sum_univ_three, Finset.sum_insert] at h1 h2 h3 h4 h5 h7 hmix ⊢
  linarith only [h1, h2, h3, h4, h5, h7, hmix, hs₀]

/-- The bounded nonspecial orders use the checked rank sums and the two composite repairs. -/
theorem rank_width_bounded {s : ℝ} {e : ℕ} (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 43 / 140)
    (he : e ∈ rankOrders) : RankWidthCapAt 420 (11 / 500) s (bound s) e := by
  intro hodd m first hm hmin _ hword
  have hword' : RankCostsAt 420 (261 / 500) e m first := by
    rw [show (261 / 500 : ℝ) = 1 / 2 + 11 / 500 by norm_num]
    exact hword
  cases hrepair : repaired e m with
  | false => exact rank_width_of_endpoints hs₀ hs₁ he hodd hm hmin hword' hrepair
  | true =>
    simp only [repaired, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrepair
    rcases hrepair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact width_twentyfive hs₀ hword'
    · exact width_twentyseven hs₀ hmin hword'

/-- Large orders use the shared integral bound after shifting the height scale to row 26's minimum. -/
theorem rank_width_large {s : ℝ} {e : ℕ} (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 43 / 140) (he : 301 ≤ e) :
    RankWidthCapAt 420 (11 / 500) s (bound s) e := by
  intro hodd m first hm hmin _ hword
  let δ := 133 / 5720 - (11 / 500 : ℝ)
  let first' (j : ℕ) := first j + δ
  have hδ : 0 ≤ δ := by norm_num [δ]
  have hmin' (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : (133 / 5720 : ℝ) ≤ first' j := by
    dsimp [first', δ]
    linarith only [hmin j hj]
  have hpair (j : ℕ) (hj : j ∈ Finset.Icc 1 m) (k : ℕ) (hk : k ∈ Finset.Icc 1 m)
      (hjk : j + k = (e + 1) / 2) : (2993 / 5720 : ℝ) ≤ first' j + first' k := by
    dsimp [first', δ]
    linarith only [hword.paired hodd hj hk hjk]
  have hrep (j : ℕ) (hj : j ∈ Finset.Icc 1 m) (p q h : ℕ) (hrow : (p, q, h) ∈ largeThresholds)
      (hjr : p * e / q < j) : (2993 / 5720 : ℝ) / h ≤ first' j := by
    have hh : 0 < h := by
      simp only [largeThresholds, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
      rcases hrow with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
        ⟨_, _, rfl⟩ <;> decide
    have hrep := hword.repeated hj hh fun d _ hd hd420 => by
      have hdodd : Odd d := by
        obtain ⟨k, hk⟩ := hd
        rw [hk] at hodd
        exact Nat.Odd.of_mul_left hodd
      exact large_repeated_rank he hdodd hd420 hrow hjr
    have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < h)).mpr
    dsimp [first']
    have hrep' := (div_le_iff₀ (by positivity : (0 : ℝ) < h)).mp hrep
    have hshift : δ ≤ δ * h := by simpa using mul_le_mul_of_nonneg_left hhR hδ
    dsimp [δ] at hshift
    nlinarith only [hrep', hshift]
  have h := large_width_cap (c := s + δ) (v := bound s) (first := first')
    (by dsimp [δ]; linarith only [hs₀]) (by dsimp [δ]; linarith only [hs₁])
    (by unfold bound; dsimp [δ]; linarith only [hs₀]) he hodd hm hmin' hpair hrep
  rw [show s + δ - 133 / 5720 = s - 11 / 500 by dsimp [δ]; ring] at h
  have hcancel (j : ℕ) : s + δ - first' j = s - first j := by dsimp [first']; ring
  simpa only [hcancel] using h

end Erdos361.Row21
