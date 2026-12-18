module

public import Erdos361.UpperBound.Rows.Row26.GateRanks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: large quotients in the moving doubled gate

At every odd order `e ≥ 301` the repeated-rank floors `ℓ/h` above the ranks `pe/q` of
`largeThresholds`, with the paired-rank floor, bound the width sum through `c` by
`e (c - A)/301 + e (c - ℓ/3)/4 + e Σ (ℓ/h' - ℓ/h) p/q`. The two gate cutoffs are
`(c, v) = (303/1000, 3/55)` and `(7/23, 89/1625)`. The proof follows anchor A15's
`large_doubled_width_cap` (`Anchors/A15/DoubledLarge.lean`) with the threshold `(2, 17, 6)`
added.
-/

@[expose] public section

namespace Erdos361.Row26

open A15

/-- A row `(p, q, h)` gives the height floor `ℓ/h` above the rank `pe/q`. -/
def largeThresholds : List (ℕ × ℕ × ℕ) :=
  [(1, 9, 7), (2, 17, 6), (3, 25, 5), (2, 13, 4), (2, 11, 3)]

private theorem odd_admissible_ge_nine {d : ℕ} (hodd : Odd d) (h420 : ¬ d ∣ 420) : 9 ≤ d := by
  by_contra! h
  interval_cases d <;> first | exact h420 (by decide) | norm_num [Nat.odd_iff] at hodd

private theorem threshold_covers_order {e d p q h : ℕ} (he : 301 ≤ e) (hd : Odd d)
    (hd420 : ¬ d ∣ 420) (hrow : (p, q, h) ∈ largeThresholds) :
    contractedRank e d ≤ h * (p * d / q) := by
  have hd₉ := odd_admissible_ge_nine hd hd420
  simp only [largeThresholds, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hrow
  by_cases hde : d = e
  · subst d
    rw [contractedRank, ite_eq_left rfl]
    rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;> omega
  · rw [contractedRank, ite_eq_right hde]
    rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · by_cases hsmall : d < 20
      · interval_cases d <;> decide
      · omega
    · by_cases hsmall : d < 22
      · interval_cases d <;> decide
      · omega
    · by_cases hsmall : d < 35
      · interval_cases d <;> first | decide | exact (hd420 (by decide)).elim |
          norm_num [Nat.odd_iff] at hd
      · omega
    · by_cases hsmall : d < 22
      · interval_cases d <;> decide
      · omega
    · by_cases hsmall : d < 33
      · interval_cases d <;> decide
      · omega

/-- Above the fractional threshold, `h` copies meet the contracted rank in both full and
proper admissible orders. -/
theorem large_repeated_rank {e d j p q h : ℕ} (he : 301 ≤ e)
    (hd : Odd d) (hd420 : ¬ d ∣ 420) (hrow : (p, q, h) ∈ largeThresholds)
    (hj : p * e / q < j) : contractedRank e d ≤ h * (j * d / e) := by
  have he₀ : 0 < e := by omega
  have hq : 0 < q := by
    simp only [largeThresholds, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hrow
    rcases hrow with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hje : p * e ≤ q * j := by
    have h := (Nat.div_lt_iff_lt_mul hq).mp hj
    simpa only [Nat.mul_comm j q] using h.le
  have hjd : p * d / q ≤ j * d / e := by
    apply (Nat.le_div_iff_mul_le he₀).mpr
    apply Nat.le_of_mul_le_mul_right (c := q) _ hq
    calc
      (p * d / q * e) * q = (p * d / q * q) * e := by ac_rfl
      _ ≤ (p * d) * e := Nat.mul_le_mul_right e (Nat.div_mul_le_self _ _)
      _ = (p * e) * d := by ac_rfl
      _ ≤ (q * j) * d := Nat.mul_le_mul_right d hje
      _ = (j * d) * q := by ac_rfl
  exact (threshold_covers_order he hd hd420 hrow).trans (Nat.mul_le_mul_left h hjd)

private noncomputable def budget : ℝ := 2993 / 5720
private noncomputable def minimum : ℝ := 133 / 5720
private noncomputable def drop7 : ℝ := budget / 7 - minimum
private noncomputable def drop6 : ℝ := budget / 6 - budget / 7
private noncomputable def drop5 : ℝ := budget / 5 - budget / 6
private noncomputable def drop4 : ℝ := budget / 4 - budget / 5
private noncomputable def drop3 : ℝ := budget / 3 - budget / 4

private noncomputable def indicator (p q e j : ℕ) : ℝ := if p * e / q < j then 1 else 0

private noncomputable def stepWidth (c : ℝ) (e j : ℕ) : ℝ :=
  c - minimum - drop7 * indicator 1 9 e j - drop6 * indicator 2 17 e j -
    drop5 * indicator 3 25 e j - drop4 * indicator 2 13 e j - drop3 * indicator 2 11 e j

private theorem width_le_step {c : ℝ} {e j : ℕ} {first : ℕ → ℝ} (hmin : minimum ≤ first j)
    (hfloor : ∀ p q h, (p, q, h) ∈ largeThresholds → p * e / q < j → budget / h ≤ first j) :
    c - first j ≤ stepWidth c e j := by
  have h76 : 1 * e / 9 ≤ 2 * e / 17 := by omega
  have h65 : 2 * e / 17 ≤ 3 * e / 25 := by omega
  have h54 : 3 * e / 25 ≤ 2 * e / 13 := by omega
  have h43 : 2 * e / 13 ≤ 2 * e / 11 := by omega
  have hf7 := hfloor 1 9 7 (by decide)
  have hf6 := hfloor 2 17 6 (by decide)
  have hf5 := hfloor 3 25 5 (by decide)
  have hf4 := hfloor 2 13 4 (by decide)
  have hf3 := hfloor 2 11 3 (by decide)
  unfold stepWidth indicator
  by_cases h3 : 2 * e / 11 < j
  · have h4 : 2 * e / 13 < j := h43.trans_lt h3
    have h5 : 3 * e / 25 < j := h54.trans_lt h4
    have h6 : 2 * e / 17 < j := h65.trans_lt h5
    have h7 : 1 * e / 9 < j := h76.trans_lt h6
    simp only [ite_eq_left h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h6, ite_eq_left h7,
      mul_one, drop7, drop6, drop5, drop4, drop3]
    linarith only [hf3 h3]
  · by_cases h4 : 2 * e / 13 < j
    · have h5 : 3 * e / 25 < j := h54.trans_lt h4
      have h6 : 2 * e / 17 < j := h65.trans_lt h5
      have h7 : 1 * e / 9 < j := h76.trans_lt h6
      simp only [ite_eq_right h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h6,
        ite_eq_left h7, mul_one, mul_zero, sub_zero, drop7, drop6, drop5, drop4]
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
              ite_eq_right h7, mul_zero, sub_zero] using sub_le_sub_left hmin c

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

/-- The upper ranks pair with complementary indices, giving an average width of at most the
cutoff minus half the word-cost floor. -/
theorem paired_width_sum_at {c cost : ℝ} {e m r : ℕ} {first : ℕ → ℝ}
    (hodd : Odd e) (hm : m ≤ (e - 1) / 2) (hr : r = min m ((e - 1) / 2 - m))
    (hpair : ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      j + k = (e + 1) / 2 → cost ≤ first j + first k) :
    ∑ j ∈ Finset.Ioc r m, (c - first j) ≤ ((m - r : ℕ) : ℝ) * (c - cost / 2) := by
  by_cases hempty : r = m
  · simp [hempty]
  have hrs : r = (e - 1) / 2 - m := by
    rw [hr]
    apply min_eq_right
    by_contra! hn
    exact hempty (hr.trans (min_eq_left hn.le))
  let rev (j : ℕ) := (e + 1) / 2 - j
  obtain ⟨k, hk⟩ := hodd
  have hrev (j : ℕ) (hj : j ∈ Finset.Ioc r m) : rev j ∈ Finset.Ioc r m := by
    simp only [Finset.mem_Ioc, rev] at *
    omega
  have hinv (j : ℕ) (hj : j ∈ Finset.Ioc r m) : rev (rev j) = j := by
    simp only [Finset.mem_Ioc, rev] at *
    omega
  have heq : ∑ j ∈ Finset.Ioc r m, (c - first (rev j)) = ∑ j ∈ Finset.Ioc r m, (c - first j) :=
    Finset.sum_nbij' rev rev hrev hrev hinv hinv (fun _ _ => rfl)
  have hbound : ∀ j ∈ Finset.Ioc r m,
      (c - first j) + (c - first (rev j)) ≤ 2 * (c - cost / 2) := by
    intro j hj
    have hjbounds := Finset.mem_Ioc.mp hj
    have hkbounds := Finset.mem_Ioc.mp (hrev j hj)
    have h := hpair j (Finset.mem_Icc.mpr ⟨by omega, hjbounds.2⟩)
      (rev j) (Finset.mem_Icc.mpr ⟨by omega, hkbounds.2⟩) (by dsimp [rev]; omega)
    linarith only [h]
  have hsum := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, heq, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc] at hsum
  linarith only [hsum]

/-- The paired-rank sum with the word cost of row 26. -/
theorem paired_width_sum {c : ℝ} {e m r : ℕ} {first : ℕ → ℝ}
    (hodd : Odd e) (hm : m ≤ (e - 1) / 2) (hr : r = min m ((e - 1) / 2 - m))
    (hpair : ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      j + k = (e + 1) / 2 → (2993 / 5720 : ℝ) ≤ first j + first k) :
    ∑ j ∈ Finset.Ioc r m, (c - first j) ≤ (m - r : ℕ) * (c - (2993 / 5720 : ℝ) / 2) :=
  paired_width_sum_at hodd hm hr hpair

/-- **Large orders.** At every odd order at least `301`, the repeated-rank floors and the
paired-rank floor bound the width sum through `c` by `e v`, once the integrated rational
envelope is at most `v`. -/
theorem large_width_cap {c v : ℝ} {e m : ℕ} {first : ℕ → ℝ}
    (hc : (2993 / 5720 : ℝ) / 2 ≤ c) (hc' : c ≤ 2 * (2993 / 5720 : ℝ) / 3)
    (hnum : (c - 133 / 5720) / 301 + (c - (2993 / 5720) / 3) / 4 +
      ((2993 / 5720) / 7 - 133 / 5720) / 9 +
      ((2993 / 5720) / 6 - (2993 / 5720) / 7) * (2 / 17) +
      ((2993 / 5720) / 5 - (2993 / 5720) / 6) * (3 / 25) +
      ((2993 / 5720) / 4 - (2993 / 5720) / 5) * (2 / 13) +
      ((2993 / 5720) / 3 - (2993 / 5720) / 4) * (2 / 11) ≤ v)
    (he : 301 ≤ e) (hodd : Odd e) (hm : m ≤ (e - 1) / 2)
    (hmin : ∀ j ∈ Finset.Icc 1 m, (133 / 5720 : ℝ) ≤ first j)
    (hpair : ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      j + k = (e + 1) / 2 → (2993 / 5720 : ℝ) ≤ first j + first k)
    (hfloor : ∀ j ∈ Finset.Icc 1 m, ∀ p q h, (p, q, h) ∈ largeThresholds →
      p * e / q < j → (2993 / 5720 : ℝ) / h ≤ first j) :
    (c - 133 / 5720) + ∑ j ∈ Finset.Icc 1 m, (c - first j) ≤ (e : ℝ) * v := by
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
  have hv : 0 ≤ c - (2993 / 5720 : ℝ) / 2 := by linarith only [hc]
  have hp := (paired_width_sum (c := c) (r := r) hodd hm rfl hpair).trans
    (mul_le_mul_of_nonneg_right hpaired hv)
  have hsteps : ∑ j ∈ Finset.Icc 1 r, (c - first j) ≤ ∑ j ∈ Finset.Icc 1 r, stepWidth c e j := by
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
    (threshold_count (p := 2) (q := 13) (e := e) (r := r) (by decide))
    (show 0 ≤ drop4 by norm_num [drop4, budget])
  have hd3 := mul_le_mul_of_nonneg_left
    (threshold_count (p := 2) (q := 11) (e := e) (r := r) (by decide))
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
  have hunpaired : ∑ j ∈ Finset.Icc 1 r, (c - first j) =
      (r : ℝ) * c - ∑ j ∈ Finset.Icc 1 r, first j := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.add_sub_cancel]
  rw [hunpaired]
  refine (add_le_add le_rfl (add_le_add hsteps hp)).trans ?_
  have heR : (301 : ℝ) ≤ e := by exact_mod_cast he
  have hz := mul_le_mul_of_nonneg_right heR
    (show 0 ≤ (c - 133 / 5720) / 301 by linarith only [hc])
  have hslope := mul_le_mul_of_nonneg_right hquarter
    (show 0 ≤ 2 * (2993 / 5720 : ℝ) / 3 - c by linarith only [hc'])
  have hendpoint := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg (α := ℝ) e)
  norm_num [budget, minimum, drop7, drop6, drop5, drop4, drop3] at hd7 hd6 hd5 hd4 hd3 ⊢
  linarith only [hd7, hd6, hd5, hd4, hd3, hz, hslope, hendpoint]

/-- The large-order width cap at a cutoff whose integrated envelope is at most `v`. -/
theorem large_mixedRankWidthCap {c v : ℝ} {e : ℕ} (hc : (2993 / 5720 : ℝ) / 2 ≤ c)
    (hc' : c ≤ 2 * (2993 / 5720 : ℝ) / 3)
    (hnum : (c - 133 / 5720) / 301 + (c - (2993 / 5720) / 3) / 4 +
      ((2993 / 5720) / 7 - 133 / 5720) / 9 +
      ((2993 / 5720) / 6 - (2993 / 5720) / 7) * (2 / 17) +
      ((2993 / 5720) / 5 - (2993 / 5720) / 6) * (3 / 25) +
      ((2993 / 5720) / 4 - (2993 / 5720) / 5) * (2 / 13) +
      ((2993 / 5720) / 3 - (2993 / 5720) / 4) * (2 / 11) ≤ v)
    (he : 301 ≤ e) : MixedRankWidthCap c v e := by
  intro hodd m first hm hmin _ hword
  refine large_width_cap hc hc' hnum he hodd hm hmin (fun _ hj _ hk => hword.paired hodd hj hk)
    fun j hj p q h hrow hrank => ?_
  have hh : 0 < h := by
    simp only [largeThresholds, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hrow
    rcases hrow with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      decide
  apply hword.repeated hj hh
  intro d _ hd h4620
  have hdodd : Odd d := by
    obtain ⟨q, hq⟩ := hd
    rw [hq] at hodd
    exact Nat.Odd.of_mul_left hodd
  exact large_repeated_rank he hdodd (fun h420 => h4620 (h420.trans (by norm_num))) hrow hrank

/-- **Large orders below `303/1000`.** The prefix through `303/1000` is at most `3/55` at
every contracted doubled quotient of order at least `301`. -/
theorem large_tailCap_low {e : ℕ} (he : 301 ≤ e) : TailCap (303 / 1000) (3 / 55) e :=
  tailCap_of_mixedRankWidthCap (by norm_num) (by norm_num) (by norm_num)
    (large_mixedRankWidthCap (by norm_num) (by norm_num) (by norm_num) he)

/-- **Large orders below `7/23`.** The prefix through `7/23` is at most `89/1625` at every
contracted doubled quotient of order at least `301`. -/
theorem large_tailCap_high {e : ℕ} (he : 301 ≤ e) : TailCap (7 / 23) (89 / 1625) e :=
  tailCap_of_mixedRankWidthCap (by norm_num) (by norm_num) (by norm_num)
    (large_mixedRankWidthCap (by norm_num) (by norm_num) (by norm_num) he)

end Erdos361.Row26
