module

public import Erdos361.UpperBound.Anchors.A15.ContractedRank
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Large quotients in the doubled gate -/

@[expose] public section

namespace Erdos361.A15

/-- A row `(p,q,h)` gives a height bound using `h` copies of a rank above `pe/q`. -/
def largeDoubledThresholds : List (ℕ × ℕ × ℕ) := [(1, 9, 7), (3, 25, 5), (2, 13, 4), (2, 11, 3)]

private theorem odd_admissible_ge_nine {d : ℕ} (hodd : Odd d) (h420 : ¬ d ∣ 420) : 9 ≤ d := by
  by_contra! h
  interval_cases d <;> first | exact h420 (by decide) | norm_num [Nat.odd_iff] at hodd

private theorem threshold_covers_order {e d p q h : ℕ} (he : 159 ≤ e) (hd : Odd d)
    (hd420 : ¬ d ∣ 420) (hrow : (p, q, h) ∈ largeDoubledThresholds) :
    contractedRank e d ≤ h * (p * d / q) := by
  have hd₉ := odd_admissible_ge_nine hd hd420
  simp only [largeDoubledThresholds, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hrow
  by_cases hde : d = e
  · subst d
    rw [contractedRank, ite_eq_left rfl]
    rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  · rw [contractedRank, ite_eq_right hde]
    rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · by_cases hsmall : d < 20
      · interval_cases d <;> decide
      · omega
    · by_cases hsmall : d < 35
      · interval_cases d <;> first | decide | exact (hd420 (by decide)).elim | norm_num [Nat.odd_iff] at hd
      · omega
    · by_cases hsmall : d < 22
      · interval_cases d <;> decide
      · omega
    · by_cases hsmall : d < 33
      · interval_cases d <;> decide
      · omega

/-- Above the fractional threshold, `h` copies meet the contracted rank in
both full and proper admissible orders. -/
theorem large_doubled_repeated_rank {e d j p q h : ℕ} (he : 159 ≤ e)
    (hd : Odd d) (hd420 : ¬ d ∣ 420) (hrow : (p, q, h) ∈ largeDoubledThresholds)
    (hj : p * e / q < j) : contractedRank e d ≤ h * (j * d / e) := by
  have he₀ : 0 < e := by omega
  have hq : 0 < q := by
    simp only [largeDoubledThresholds, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hrow
    rcases hrow with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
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

/-- Two ranks whose sum reaches the full-order threshold also reach each
proper-order threshold after contraction. -/
theorem paired_contractedRank {e d j k : ℕ} (he : Odd e) (hd : 0 < d) (hde : d ∣ e)
    (hjk : j + k = (e + 1) / 2) : contractedRank e d ≤ j * d / e + k * d / e := by
  have he₀ : 0 < e := by obtain ⟨m, hm⟩ := he; omega
  by_cases hef : d = e
  · subst d
    simpa only [contractedRank, ite_true, Nat.mul_div_cancel _ he₀] using hjk.ge
  · obtain ⟨q, heq⟩ := hde
    have hq : 0 < q := by
      by_contra! h
      have : q = 0 := by omega
      simp [this] at heq
      omega
    have hdo : Odd d := by rw [heq] at he; exact Nat.Odd.of_mul_left he
    obtain ⟨t, ht⟩ := hdo
    have hlow : t * q ≤ j + k := by
      rw [hjk]
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      calc
        t * q * 2 = (2 * t) * q := by ac_rfl
        _ ≤ (2 * t) * q + q + 1 := by omega
        _ = e + 1 := by rw [heq, ht, Nat.add_mul, Nat.one_mul]
    have hdiv : t ≤ (j + k) / q := (Nat.le_div_iff_mul_le hq).mpr hlow
    have hsum := hdiv.trans (Nat.add_div_le_div_add_div_add_one j k q)
    have hcancel (r : ℕ) : r * d / e = r / q := by
      rw [heq, Nat.mul_comm r d, Nat.mul_div_mul_left _ _ hd]
    rw [contractedRank, ite_eq_right hef, hcancel, hcancel, show (d - 3) / 2 = t - 1 by omega]
    exact Nat.sub_le_iff_le_add.mpr hsum

private noncomputable def cutoff : ℝ := 921 / 3080
private noncomputable def minimum : ℝ := 27 / 1000
private noncomputable def budget : ℝ := 527 / 1000
private noncomputable def pairedWidth : ℝ := cutoff - budget / 2
private noncomputable def drop7 : ℝ := budget / 7 - minimum
private noncomputable def drop5 : ℝ := budget / 5 - budget / 7
private noncomputable def drop4 : ℝ := budget / 4 - budget / 5
private noncomputable def drop3 : ℝ := budget / 3 - budget / 4

private noncomputable def indicator (p q e j : ℕ) : ℝ := if p * e / q < j then 1 else 0

private noncomputable def stepWidth (e j : ℕ) : ℝ :=
  cutoff - minimum - drop7 * indicator 1 9 e j - drop5 * indicator 3 25 e j -
    drop4 * indicator 2 13 e j - drop3 * indicator 2 11 e j

private theorem width_le_step {e j : ℕ} {first : ℕ → ℝ} (hmin : minimum ≤ first j)
    (hfloor : ∀ p q h, (p, q, h) ∈ largeDoubledThresholds → p * e / q < j → budget / h ≤ first j) :
    cutoff - first j ≤ stepWidth e j := by
  have h75 : 1 * e / 9 ≤ 3 * e / 25 := by omega
  have h54 : 3 * e / 25 ≤ 2 * e / 13 := by omega
  have h43 : 2 * e / 13 ≤ 2 * e / 11 := by omega
  have hf7 := hfloor 1 9 7 (by decide)
  have hf5 := hfloor 3 25 5 (by decide)
  have hf4 := hfloor 2 13 4 (by decide)
  have hf3 := hfloor 2 11 3 (by decide)
  unfold stepWidth indicator
  by_cases h3 : 2 * e / 11 < j
  · have h4 : 2 * e / 13 < j := h43.trans_lt h3
    have h5 : 3 * e / 25 < j := h54.trans_lt h4
    have h7 : 1 * e / 9 < j := h75.trans_lt h5
    simp only [ite_eq_left h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h7, mul_one, drop7, drop5, drop4, drop3]
    linarith only [hf3 h3]
  · by_cases h4 : 2 * e / 13 < j
    · have h5 : 3 * e / 25 < j := h54.trans_lt h4
      have h7 : 1 * e / 9 < j := h75.trans_lt h5
      simp only [ite_eq_right h3, ite_eq_left h4, ite_eq_left h5, ite_eq_left h7, mul_one, mul_zero, sub_zero,
        drop7, drop5, drop4]
      linarith only [hf4 h4]
    · by_cases h5 : 3 * e / 25 < j
      · have h7 : 1 * e / 9 < j := h75.trans_lt h5
        simp only [ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, ite_eq_left h7, mul_one, mul_zero, sub_zero, drop7, drop5]
        linarith only [hf5 h5]
      · by_cases h7 : 1 * e / 9 < j
        · simp only [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h7, mul_one, mul_zero, sub_zero, drop7]
          linarith only [hf7 h7]
        · simpa only [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h7, mul_zero, sub_zero] using
            sub_le_sub_left hmin cutoff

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

private theorem paired_width_sum {e m r : ℕ} {first : ℕ → ℝ}
    (hodd : Odd e) (hm : m ≤ (e - 1) / 2) (hr : r = min m ((e - 1) / 2 - m))
    (hpair : ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      j + k = (e + 1) / 2 → budget ≤ first j + first k) :
    ∑ j ∈ Finset.Ioc r m, (cutoff - first j) ≤ ((m - r : ℕ) : ℝ) * pairedWidth := by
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
  have heq : ∑ j ∈ Finset.Ioc r m, (cutoff - first (rev j)) =
      ∑ j ∈ Finset.Ioc r m, (cutoff - first j) :=
    Finset.sum_nbij' rev rev hrev hrev hinv hinv (fun _ _ => rfl)
  have hbound : ∀ j ∈ Finset.Ioc r m,
      (cutoff - first j) + (cutoff - first (rev j)) ≤ 2 * pairedWidth := by
    intro j hj
    have hjbounds := Finset.mem_Ioc.mp hj
    have hkbounds := Finset.mem_Ioc.mp (hrev j hj)
    have h := hpair j (Finset.mem_Icc.mpr ⟨by omega, hjbounds.2⟩)
      (rev j) (Finset.mem_Icc.mpr ⟨by omega, hkbounds.2⟩) (by dsimp [rev]; omega)
    dsimp only [pairedWidth]
    linarith only [h]
  have hsum := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, heq, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc] at hsum
  linarith only [hsum]

/-- The upper ranks pair with complementary indices, giving an average width
of at most the anchor cutoff minus half the complementary budget. -/
theorem doubled_paired_width_sum {e m r : ℕ} {first : ℕ → ℝ}
    (hodd : Odd e) (hm : m ≤ (e - 1) / 2) (hr : r = min m ((e - 1) / 2 - m))
    (hpair : ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      j + k = (e + 1) / 2 → (527 / 1000 : ℝ) ≤ first j + first k) :
    ∑ j ∈ Finset.Ioc r m, (921 / 3080 - first j) ≤
      ((m - r : ℕ) : ℝ) * (921 / 3080 - (527 / 1000) / 2) :=
  paired_width_sum hodd hm hr hpair

/-- At every odd order at least 159, the four repeated rank floors and the
paired-rank floor bound the physical prefix. The proof counts sampled ranks
above each threshold and uses one rational endpoint comparison. -/
theorem large_doubled_width_cap {e m : ℕ} {first : ℕ → ℝ}
    (he : 159 ≤ e) (hodd : Odd e) (hm : m ≤ (e - 1) / 2)
    (hmin : ∀ j ∈ Finset.Icc 1 m, (27 / 1000 : ℝ) ≤ first j)
    (hpair : ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
      j + k = (e + 1) / 2 → (527 / 1000 : ℝ) ≤ first j + first k)
    (hfloor : ∀ j ∈ Finset.Icc 1 m, ∀ p q h, (p, q, h) ∈ largeDoubledThresholds →
      p * e / q < j → (527 / 1000 : ℝ) / h ≤ first j) :
    (921 / 3080 - 27 / 1000 : ℝ) + ∑ j ∈ Finset.Icc 1 m, (921 / 3080 - first j) ≤
      (e : ℝ) * (3 / 56) := by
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
  have hp := (paired_width_sum (r := r) hodd hm rfl hpair).trans (mul_le_mul_of_nonneg_right hpaired hv)
  have hsteps : ∑ j ∈ Finset.Icc 1 r, (cutoff - first j) ≤
      ∑ j ∈ Finset.Icc 1 r, stepWidth e j := by
    apply Finset.sum_le_sum
    intro j hj
    have hjb := Finset.mem_Icc.mp hj
    have hj' : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hjb.1, hjb.2.trans hrm⟩
    exact width_le_step (hmin j hj') (hfloor j hj')
  have hd7 := mul_le_mul_of_nonneg_left (threshold_count (p := 1) (q := 9) (e := e) (r := r) (by decide))
    (show 0 ≤ drop7 by norm_num [drop7, budget, minimum])
  have hd5 := mul_le_mul_of_nonneg_left (threshold_count (p := 3) (q := 25) (e := e) (r := r) (by decide))
    (show 0 ≤ drop5 by norm_num [drop5, budget])
  have hd4 := mul_le_mul_of_nonneg_left (threshold_count (p := 2) (q := 13) (e := e) (r := r) (by decide))
    (show 0 ≤ drop4 by norm_num [drop4, budget])
  have hd3 := mul_le_mul_of_nonneg_left (threshold_count (p := 2) (q := 11) (e := e) (r := r) (by decide))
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
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hunpaired]
  refine (add_le_add le_rfl (add_le_add hsteps hp)).trans ?_
  have hz := mul_le_mul_of_nonneg_right (show (159 : ℝ) ≤ e by exact_mod_cast he)
    (show 0 ≤ (cutoff - minimum) / 159 by norm_num [cutoff, minimum])
  have hslope := mul_le_mul_of_nonneg_right hquarter
    (show 0 ≤ cutoff - budget / 3 - 2 * pairedWidth by norm_num [cutoff, budget, pairedWidth])
  have hendpoint := mul_le_mul_of_nonneg_left
    (show (cutoff - minimum) / 159 + pairedWidth / 2 +
        (cutoff - budget / 3 - 2 * pairedWidth) / 4 + drop7 / 9 + drop5 * (3 / 25) +
        drop4 * (2 / 13) + drop3 * (2 / 11) ≤ (3 / 56 : ℝ) by
      norm_num [cutoff, minimum, budget, pairedWidth, drop7, drop5, drop4, drop3])
    (Nat.cast_nonneg (α := ℝ) e)
  norm_num [cutoff, minimum, budget, pairedWidth, drop7, drop5, drop4, drop3] at hd7 hd5 hd4 hd3 hz hslope hendpoint ⊢
  linarith only [hd7, hd5, hd4, hd3, hz, hslope, hendpoint]

end Erdos361.A15
