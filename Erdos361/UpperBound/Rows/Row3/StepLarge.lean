module

public import Erdos361.UpperBound.Rows.Row3.StepRanks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the large orders of the step doubled pair

At an odd order `e ≥ 251` the rank widths of the doubled pair fit `e μ` with five floors: a rank
`j > p e/q` reaches every contracted rank with `h` copies, so its first height is at least
`ℓ/h`, for the rows `(p, q, h) = (1, 9, 7), (2, 17, 6), (3, 25, 5), (4, 29, 4), (3, 17, 3)`. The
ranks above `min(m, (e - 1)/2 - m)` are paired. Counting the ranks above each threshold leaves
one rational comparison at the endpoint `e = 251`, `0.054430 < μ = 3/55`. -/

@[expose] public section

namespace Erdos361.Row3

open A15

/-- A row `(p, q, h)`: `h` copies of a rank above `p e/q` reach every contracted rank. -/
def stepLargeRows : List (ℕ × ℕ × ℕ) := [(1, 9, 7), (2, 17, 6), (3, 25, 5), (4, 29, 4), (3, 17, 3)]

private theorem odd_admissible_ge_nine {d : ℕ} (hodd : Odd d) (hq : ¬ d ∣ 60060) : 9 ≤ d := by
  by_contra! h
  interval_cases d <;> first | exact hq (by decide) | norm_num [Nat.odd_iff] at hodd

private theorem row_covers_order {e d p q h : ℕ} (he : 251 ≤ e) (hd : Odd d)
    (hq : ¬ d ∣ 60060) (hrow : (p, q, h) ∈ stepLargeRows) :
    contractedRank e d ≤ h * (p * d / q) := by
  have hd₉ := odd_admissible_ge_nine hd hq
  simp only [stepLargeRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
  by_cases hde : d = e
  · subst d
    rw [contractedRank, ite_eq_left rfl]
    rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;> omega
  · rw [contractedRank, ite_eq_right hde]
    by_cases hsmall : d < 50
    · interval_cases d <;>
        rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;>
        first | decide | exact (hq (by decide)).elim | norm_num [Nat.odd_iff] at hd
    · rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;> omega

/-- Above the threshold `p e/q` of a row, `h` copies of a rank reach the contracted rank of every
admissible divisor. -/
theorem step_large_repeated_rank {e d j p q h : ℕ} (he : 251 ≤ e)
    (hd : Odd d) (hq : ¬ d ∣ 60060) (hrow : (p, q, h) ∈ stepLargeRows)
    (hj : p * e / q < j) : contractedRank e d ≤ h * (j * d / e) := by
  have he₀ : 0 < e := by omega
  have hq₀ : 0 < q := by
    simp only [stepLargeRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
    rcases hrow with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hje : p * e ≤ q * j := by
    have h := (Nat.div_lt_iff_lt_mul hq₀).mp hj
    simpa only [Nat.mul_comm j q] using h.le
  have hjd : p * d / q ≤ j * d / e := by
    apply (Nat.le_div_iff_mul_le he₀).mpr
    apply Nat.le_of_mul_le_mul_right (c := q) _ hq₀
    calc
      (p * d / q * e) * q = (p * d / q * q) * e := by ac_rfl
      _ ≤ (p * d) * e := Nat.mul_le_mul_right e (Nat.div_mul_le_self _ _)
      _ = (p * e) * d := by ac_rfl
      _ ≤ (q * j) * d := Nat.mul_le_mul_right d hje
      _ = (j * d) * q := by ac_rfl
  exact (row_covers_order he hd hq hrow).trans (Nat.mul_le_mul_left h hjd)

private noncomputable def cutoff : ℝ := 67 / 220
private noncomputable def minimum : ℝ := 11 / 500
private noncomputable def budget : ℝ := 261 / 500
private noncomputable def pairedWidth : ℝ := cutoff - budget / 2
private noncomputable def drop7 : ℝ := budget / 7 - minimum
private noncomputable def drop6 : ℝ := budget / 6 - budget / 7
private noncomputable def drop5 : ℝ := budget / 5 - budget / 6
private noncomputable def drop4 : ℝ := budget / 4 - budget / 5
private noncomputable def drop3 : ℝ := budget / 3 - budget / 4

private noncomputable def indicator (p q e j : ℕ) : ℝ := if p * e / q < j then 1 else 0

private noncomputable def stepWidth (e j : ℕ) : ℝ :=
  cutoff - minimum - drop7 * indicator 1 9 e j - drop6 * indicator 2 17 e j -
    drop5 * indicator 3 25 e j - drop4 * indicator 4 29 e j - drop3 * indicator 3 17 e j

private theorem width_le_step {e j : ℕ} {first : ℕ → ℝ} (hmin : minimum ≤ first j)
    (hfloor : ∀ p q h, (p, q, h) ∈ stepLargeRows → p * e / q < j → budget / h ≤ first j) :
    cutoff - first j ≤ stepWidth e j := by
  have h76 : 1 * e / 9 ≤ 2 * e / 17 := by omega
  have h65 : 2 * e / 17 ≤ 3 * e / 25 := by omega
  have h54 : 3 * e / 25 ≤ 4 * e / 29 := by omega
  have h43 : 4 * e / 29 ≤ 3 * e / 17 := by omega
  have hf7 := hfloor 1 9 7 (by decide)
  have hf6 := hfloor 2 17 6 (by decide)
  have hf5 := hfloor 3 25 5 (by decide)
  have hf4 := hfloor 4 29 4 (by decide)
  have hf3 := hfloor 3 17 3 (by decide)
  unfold stepWidth indicator
  by_cases h3 : 3 * e / 17 < j
  · have h4 : 4 * e / 29 < j := h43.trans_lt h3
    have h5 : 3 * e / 25 < j := h54.trans_lt h4
    have h6 : 2 * e / 17 < j := h65.trans_lt h5
    have h7 : 1 * e / 9 < j := h76.trans_lt h6
    simp only [ite_eq_left h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h6, ite_eq_left h7,
      mul_one, drop7, drop6, drop5, drop4, drop3]
    linarith only [hf3 h3]
  · by_cases h4 : 4 * e / 29 < j
    · have h5 : 3 * e / 25 < j := h54.trans_lt h4
      have h6 : 2 * e / 17 < j := h65.trans_lt h5
      have h7 : 1 * e / 9 < j := h76.trans_lt h6
      simp only [ite_eq_right h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h6, ite_eq_left h7,
        mul_one, mul_zero, sub_zero, drop7, drop6, drop5, drop4]
      linarith only [hf4 h4]
    · by_cases h5 : 3 * e / 25 < j
      · have h6 : 2 * e / 17 < j := h65.trans_lt h5
        have h7 : 1 * e / 9 < j := h76.trans_lt h6
        simp only [ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, ite_eq_left h6,
          ite_eq_left h7, mul_one, mul_zero, sub_zero, drop7, drop6, drop5]
        linarith only [hf5 h5]
      · by_cases h6 : 2 * e / 17 < j
        · have h7 : 1 * e / 9 < j := h76.trans_lt h6
          simp only [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6,
            ite_eq_left h7, mul_one, mul_zero, sub_zero, drop7, drop6]
          linarith only [hf6 h6]
        · by_cases h7 : 1 * e / 9 < j
          · simp only [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
              ite_eq_left h7, mul_one, mul_zero, sub_zero, drop7]
            linarith only [hf7 h7]
          · simpa only [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
              ite_eq_right h7, mul_zero, sub_zero] using sub_le_sub_left hmin cutoff

private theorem threshold_count {p q e r : ℕ} (hq : 0 < q) :
    (r : ℝ) - (p : ℝ) * e / q ≤ ∑ j ∈ Finset.Icc 1 r, indicator p q e j := by
  let n := p * e / q
  have hfilter : (Finset.Icc 1 r).filter (fun j => n < j) = Finset.Icc (n + 1) r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨Nat.succ_le_of_lt h.2, h.1.2⟩,
      fun h => ⟨⟨Nat.succ_le_of_lt ((Nat.zero_le n).trans_lt (Nat.lt_of_succ_le h.1)), h.2⟩,
        Nat.lt_of_succ_le h.1⟩⟩
  have hsum : ∑ j ∈ Finset.Icc 1 r, indicator p q e j = ((r - n : ℕ) : ℝ) := by
    change (∑ j ∈ Finset.Icc 1 r, if n < j then (1 : ℝ) else 0) = _
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
      Nat.add_sub_add_right]
  have hn : (n : ℝ) ≤ (p : ℝ) * e / q := by
    apply (le_div_iff₀ (by exact_mod_cast hq : (0 : ℝ) < q)).mpr
    exact_mod_cast Nat.div_mul_le_self (p * e) q
  have hr : (r : ℝ) ≤ ((r - n : ℕ) : ℝ) + n := by
    exact_mod_cast (show r ≤ r - n + n by omega)
  linarith only [hsum, hn, hr]

private theorem large_width_cap {e m : ℕ} {first : ℕ → ℝ}
    (he : 251 ≤ e) (hodd : Odd e) (hm : m ≤ (e - 1) / 2)
    (hmin : ∀ j ∈ Finset.Icc 1 m, (11 / 500 : ℝ) ≤ first j)
    (hpair : ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      j + k = (e + 1) / 2 → (261 / 500 : ℝ) ≤ first j + first k)
    (hfloor : ∀ j ∈ Finset.Icc 1 m, ∀ p q h, (p, q, h) ∈ stepLargeRows →
      p * e / q < j → (261 / 500 : ℝ) / h ≤ first j) :
    (67 / 220 - 11 / 500 : ℝ) + ∑ j ∈ Finset.Icc 1 m, (67 / 220 - first j) ≤
      (e : ℝ) * (3 / 55) := by
  change cutoff - minimum + ∑ j ∈ Finset.Icc 1 m, (cutoff - first j) ≤ _
  let r := min m ((e - 1) / 2 - m)
  have hrm : r ≤ m := min_le_left _ _
  have hr₀ : r ≤ (e - 1) / 2 - m := min_le_right _ _
  have hquarter : (r : ℝ) ≤ (e : ℝ) / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    exact_mod_cast (show r * 4 ≤ e by omega)
  have hpaired : ((m - r : ℕ) : ℝ) ≤ (e : ℝ) / 2 - 2 * r := by
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      (show ((m : ℝ) + r) * 2 ≤ e by exact_mod_cast (show (m + r) * 2 ≤ e by omega))
    rw [Nat.cast_sub hrm]
    linarith only [h]
  have hv : 0 ≤ pairedWidth := by norm_num [pairedWidth, cutoff, budget]
  have hp := (step_paired_width_sum (r := r) hodd hm rfl hpair).trans
    (mul_le_mul_of_nonneg_right hpaired (by norm_num : (0 : ℝ) ≤ 67 / 220 - (261 / 500) / 2))
  have hsteps : ∑ j ∈ Finset.Icc 1 r, (cutoff - first j) ≤
      ∑ j ∈ Finset.Icc 1 r, stepWidth e j := by
    apply Finset.sum_le_sum
    intro j hj
    have hjb := Finset.mem_Icc.mp hj
    have hj' : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hjb.1, hjb.2.trans hrm⟩
    exact width_le_step (hmin j hj') (hfloor j hj')
  have hd7 := mul_le_mul_of_nonneg_left
    (threshold_count (p := 1) (q := 9) (e := e) (r := r) (by decide))
    (show 0 ≤ drop7 by norm_num [drop7, budget, minimum])
  have hd6 := mul_le_mul_of_nonneg_left
    (threshold_count (p := 2) (q := 17) (e := e) (r := r) (by decide))
    (show 0 ≤ drop6 by norm_num [drop6, budget])
  have hd5 := mul_le_mul_of_nonneg_left
    (threshold_count (p := 3) (q := 25) (e := e) (r := r) (by decide))
    (show 0 ≤ drop5 by norm_num [drop5, budget])
  have hd4 := mul_le_mul_of_nonneg_left
    (threshold_count (p := 4) (q := 29) (e := e) (r := r) (by decide))
    (show 0 ≤ drop4 by norm_num [drop4, budget])
  have hd3 := mul_le_mul_of_nonneg_left
    (threshold_count (p := 3) (q := 17) (e := e) (r := r) (by decide))
    (show 0 ≤ drop3 by norm_num [drop3, budget])
  simp only [stepWidth, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Nat.card_Icc, Nat.add_sub_cancel] at hsteps
  have hsplit : Finset.Icc 1 r ∪ Finset.Ioc r m = Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Ioc r m) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hsplit, Finset.sum_union hdisj]
  have hunpaired : ∑ j ∈ Finset.Icc 1 r, (cutoff - first j) =
      (r : ℝ) * cutoff - ∑ j ∈ Finset.Icc 1 r, first j := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.add_sub_cancel]
  rw [hunpaired]
  refine (add_le_add le_rfl (add_le_add hsteps hp)).trans ?_
  have hz := mul_le_mul_of_nonneg_right (show (251 : ℝ) ≤ e by exact_mod_cast he)
    (show 0 ≤ (cutoff - minimum) / 251 by norm_num [cutoff, minimum])
  have hslope := mul_le_mul_of_nonneg_right hquarter
    (show 0 ≤ cutoff - budget / 3 - 2 * pairedWidth by norm_num [cutoff, budget, pairedWidth])
  have hendpoint := mul_le_mul_of_nonneg_left
    (show (cutoff - minimum) / 251 + pairedWidth / 2 +
        (cutoff - budget / 3 - 2 * pairedWidth) / 4 + drop7 / 9 + drop6 * (2 / 17) +
        drop5 * (3 / 25) + drop4 * (4 / 29) + drop3 * (3 / 17) ≤ (3 / 55 : ℝ) by
      norm_num [cutoff, minimum, budget, pairedWidth, drop7, drop6, drop5, drop4, drop3])
    (Nat.cast_nonneg (α := ℝ) e)
  norm_num [cutoff, minimum, budget, pairedWidth, drop7, drop6, drop5, drop4, drop3]
    at hd7 hd6 hd5 hd4 hd3 hz hslope hendpoint ⊢
  linarith only [hd7, hd6, hd5, hd4, hd3, hz, hslope, hendpoint]

/-- **The large orders.** Every odd order `e ≥ 251` has the width bound of the ranks. -/
theorem step_large_cap {e : ℕ} (he : 251 ≤ e) : StepRankCap e := by
  intro hodd m first hm hmin _ _ hword
  refine large_width_cap he hodd hm hmin (fun _ hj _ hk => hword.paired hodd hj hk)
    fun j hj p q h hrow hrank => ?_
  have hh : 0 < h := by
    simp only [stepLargeRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
    rcases hrow with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
  apply hword.repeated hj hh
  intro d _ hd hdq
  have hdodd : Odd d := by
    obtain ⟨k, hk⟩ := hd
    rw [hk] at hodd
    exact Nat.Odd.of_mul_left hodd
  exact step_large_repeated_rank he hdodd hdq hrow hrank

end Erdos361.Row3
