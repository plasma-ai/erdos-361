module

public import Erdos361.UpperBound.Rows.Row3.StepRanks
import Erdos361.Certificates.Row3Doubled.Cover
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the census of the step doubled pair

At an admissible odd order `9 ≤ e < 251` other than `9` and `17`, the ranks have the width
bound of the doubled pair (at `a₀ = 11/500`). The certificate
`Certificates.Row3Doubled.census_cap` bounds every cardinality `m` by the repeated-rank floors
of the first `min(m, (e - 1)/2 - m)` ranks and pairs above them, except at nine cardinalities,
where one mixed word of ranks, with the floors, the pairs and the order of the first heights,
closes the bound by hand. -/

@[expose] public section

namespace Erdos361.Row3

open A15
open Certificates.Row3Doubled (capU census_cap mixedCases reps reps_hit reps_le supportOrders
  unitW widthU)

private theorem zero_width : (67 / 220 - 11 / 500 : ℝ) ≤ (widthU 0 : ℝ) / unitW := by
  norm_num [widthU, Certificates.Row3Doubled.cutU, Certificates.Row3Doubled.minU, unitW]

private theorem repeated_width {h : ℕ} (hh : 0 < h) (hmax : h ≤ 23) :
    (67 / 220 - (261 / 500) / h : ℝ) ≤ (widthU h : ℝ) / unitW := by
  interval_cases h <;> norm_num [widthU, Certificates.Row3Doubled.cutU,
    Certificates.Row3Doubled.minU, Certificates.Row3Doubled.budU, unitW]

/-- The census bound at a cardinality gives the width bound. -/
private theorem cap_of_census {e m : ℕ} {first : ℕ → ℝ} (hodd : Odd e) (hm : m ≤ (e - 1) / 2)
    (hmin : ∀ j ∈ Finset.Icc 1 m, (11 / 500 : ℝ) ≤ first j) (hword : StepRankCosts e m first)
    (hcensus : widthU 0 + ∑ j ∈ Finset.Icc 1 (min m ((e - 1) / 2 - m)), widthU (reps e j) +
      (m - min m ((e - 1) / 2 - m)) * widthU 2 ≤ e * capU) :
    (67 / 220 - 11 / 500 : ℝ) + ∑ j ∈ Finset.Icc 1 m, (67 / 220 - first j) ≤
      (e : ℝ) * (3 / 55) := by
  set r := min m ((e - 1) / 2 - m) with hr
  have hrm : r ≤ m := min_le_left _ _
  have hW : (0 : ℝ) < unitW := by norm_num [unitW]
  have hsamples (j : ℕ) (hj : j ∈ Finset.Icc 1 r) :
      67 / 220 - first j ≤ (widthU (reps e j) : ℝ) / unitW := by
    have hjb := Finset.mem_Icc.mp hj
    have hj' : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hjb.1, hjb.2.trans hrm⟩
    by_cases hz : reps e j = 0
    · rw [hz]
      exact (sub_le_sub_left (hmin j hj') _).trans zero_width
    · have hpos := Nat.pos_of_ne_zero hz
      have hf := hword.repeated hj' hpos fun d _ hd hq => reps_hit hodd hd hq hpos
      exact (sub_le_sub_left hf _).trans (repeated_width hpos (reps_le e j))
  have hsmall : ∑ j ∈ Finset.Icc 1 r, ((67 / 220 : ℝ) - first j) ≤
      ((∑ j ∈ Finset.Icc 1 r, widthU (reps e j) : ℕ) : ℝ) / unitW := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum hsamples
  have hpaired : ∑ j ∈ Finset.Ioc r m, ((67 / 220 : ℝ) - first j) ≤
      (((m - r) * widthU 2 : ℕ) : ℝ) / unitW := by
    have hp := step_paired_width_sum (r := r) hodd hm hr fun _ hj _ hk hjk =>
      hword.paired hodd hj hk hjk
    have h := mul_le_mul_of_nonneg_left (repeated_width (by decide : 0 < 2) (by decide))
      (Nat.cast_nonneg (α := ℝ) (m - r))
    exact hp.trans (by simpa only [Nat.cast_mul, mul_div_assoc, Nat.cast_ofNat] using h)
  have hsplit : Finset.Icc 1 r ∪ Finset.Ioc r m = Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Ioc r m) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← hsplit, Finset.sum_union hdisj]
  refine (add_le_add zero_width (add_le_add hsmall hpaired)).trans ?_
  rw [← add_div, ← add_div]
  apply (div_le_iff₀ hW).mpr
  have hR : (widthU 0 : ℝ) + ((∑ j ∈ Finset.Icc 1 r, widthU (reps e j) : ℕ) : ℝ) +
      (((m - r) * widthU 2 : ℕ) : ℝ) ≤ (e : ℝ) * capU := by exact_mod_cast hcensus
  have hcap : (capU : ℝ) = 3 / 55 * unitW := by norm_num [capU, unitW]
  rw [hcap] at hR
  linarith only [hR]

/-- **The census orders.** Every admissible odd order `9 ≤ e < 251` other than `9` and `17` has
the width bound of the ranks. -/
theorem step_census_cap {e : ℕ} (he₉ : 9 ≤ e) (he : e < 251) (hdvd : ¬ e ∣ 60060) (h9 : e ≠ 9)
    (h17 : e ≠ 17) : StepRankCap e := by
  intro hodd m first hm hmin hmax hmono hword
  have hsupp : e ∉ supportOrders := by simp [supportOrders, h9, h17]
  by_cases hmix : (e, m) ∉ mixedCases
  · exact cap_of_census hodd hm hmin hword (census_cap he₉ he hodd hdvd hsupp hm hmix)
  have he₀ : 0 < e := by omega
  have hc {k : ℕ} {f : ℕ → ℕ}
      (hc : ∀ d < e + 1, 1 < d → e % d = 0 → 60060 % d ≠ 0 → contractedRank e d ≤ f d) :
      ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 60060 → contractedRank e d ≤ f d :=
    fun d hd hdv hq => hc d (Nat.lt_succ_of_le (Nat.le_of_dvd he₀ hdv)) hd
      (Nat.mod_eq_zero_of_dvd hdv) fun h0 => hq (Nat.dvd_of_mod_eq_zero h0)
  have hf (j h : ℕ) (x : ℝ) (hx : (h : ℝ) = x) (hj : j ∈ Finset.Icc 1 m) (hh : 0 < h)
      (hj' : ∀ d < e + 1, 1 < d → e % d = 0 → 60060 % d ≠ 0 →
        contractedRank e d ≤ h * (j * d / e)) : (261 / 500 : ℝ) / x ≤ first j :=
    hx ▸ hword.repeated hj hh (hc (k := 0) hj')
  have hdiv {k : ℕ} {ranks : Fin k → ℕ}
      (hr : ∀ d < e + 1, 1 < d → e % d = 0 → 60060 % d ≠ 0 →
        contractedRank e d ≤ ∑ i, ranks i * d / e) :
      ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 60060 → contractedRank e d ≤ ∑ i, ranks i * d / e :=
    hc (k := 0) hr
  have hmono' (j k : ℕ) (hj : j ∈ Finset.Icc 1 m) (hk : k ∈ Finset.Icc 1 m) (hjk : j ≤ k) :
      first j ≤ first k :=
    hmono (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hk) hjk
  push Not at hmix
  simp only [mixedCases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmix
  rcases hmix with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `(e, m) = (19, 4)`: the word `1, 2, 3, 4`
    have h1 := hf 1 10 10 (by norm_num) (by decide) (by decide) (by decide)
    have h2 := hf 2 5 5 (by norm_num) (by decide) (by decide) (by decide)
    have h3 := hf 3 4 4 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := hf 4 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have hm1 := hmono' 1 2 (by decide) (by decide) (by decide)
    have hm2 := hmono' 2 3 (by decide) (by decide) (by decide)
    have hm3 := hmono' 3 4 (by decide) (by decide) (by decide)
    have hc4 := hmax 4 (by decide)
    have hw := hword (![1, 2, 3, 4]) (fun i => by fin_cases i <;> decide) (hdiv (by decide))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      at hw
    rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [hc4, h1, h2, h3, h4, hm1, hm2, hm3, hw]
  · -- `(e, m) = (19, 5)`: the word `1, 2, 3, 4`
    have h1 := hf 1 10 10 (by norm_num) (by decide) (by decide) (by decide)
    have h2 := hf 2 5 5 (by norm_num) (by decide) (by decide) (by decide)
    have h3 := hf 3 4 4 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := hf 4 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h5 := hf 5 2 2 (by norm_num) (by decide) (by decide) (by decide)
    have hp5 := hword.paired hodd (j := 5) (k := 5) (by decide) (by decide) rfl
    have hm1 := hmono' 1 2 (by decide) (by decide) (by decide)
    have hm2 := hmono' 2 3 (by decide) (by decide) (by decide)
    have hm3 := hmono' 3 4 (by decide) (by decide) (by decide)
    have hm4 := hmono' 4 5 (by decide) (by decide) (by decide)
    have hc5 := hmax 5 (by decide)
    have hw := hword (![1, 2, 3, 4]) (fun i => by fin_cases i <;> decide) (hdiv (by decide))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      at hw
    rw [show Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [hc5, h1, h2, h3, h4, h5, hp5, hm1, hm2, hm3, hm4, hw]
  · -- `(e, m) = (19, 6)`: the word `1, 3, 6`
    have h1 := hf 1 10 10 (by norm_num) (by decide) (by decide) (by decide)
    have h2 := hf 2 5 5 (by norm_num) (by decide) (by decide) (by decide)
    have h3 := hf 3 4 4 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := hf 4 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h5 := hf 5 2 2 (by norm_num) (by decide) (by decide) (by decide)
    have h6 := hf 6 2 2 (by norm_num) (by decide) (by decide) (by decide)
    have hp4 := hword.paired hodd (j := 4) (k := 6) (by decide) (by decide) rfl
    have hp5 := hword.paired hodd (j := 5) (k := 5) (by decide) (by decide) rfl
    have hm1 := hmono' 1 2 (by decide) (by decide) (by decide)
    have hm2 := hmono' 2 3 (by decide) (by decide) (by decide)
    have hm3 := hmono' 3 4 (by decide) (by decide) (by decide)
    have hm4 := hmono' 4 5 (by decide) (by decide) (by decide)
    have hm5 := hmono' 5 6 (by decide) (by decide) (by decide)
    have hc6 := hmax 6 (by decide)
    have hw := hword (![1, 3, 6]) (fun i => by fin_cases i <;> decide) (hdiv (by decide))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      at hw
    rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [hc6, h1, h2, h3, h4, h5, h6, hp4, hp5, hm1, hm2, hm3, hm4, hm5, hw]
  · -- `(e, m) = (25, 6)`: the word `3, 4, 6`
    have h1 := hf 1 13 13 (by norm_num) (by decide) (by decide) (by decide)
    have h2 := hf 2 7 7 (by norm_num) (by decide) (by decide) (by decide)
    have h3 := hf 3 5 5 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := hf 4 4 4 (by norm_num) (by decide) (by decide) (by decide)
    have h5 := hf 5 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h6 := hf 6 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have hm1 := hmono' 1 2 (by decide) (by decide) (by decide)
    have hm2 := hmono' 2 3 (by decide) (by decide) (by decide)
    have hm3 := hmono' 3 4 (by decide) (by decide) (by decide)
    have hm4 := hmono' 4 5 (by decide) (by decide) (by decide)
    have hm5 := hmono' 5 6 (by decide) (by decide) (by decide)
    have hc6 := hmax 6 (by decide)
    have hw := hword (![3, 4, 6]) (fun i => by fin_cases i <;> decide) (hdiv (by decide))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      at hw
    rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [hc6, h1, h2, h3, h4, h5, h6, hm1, hm2, hm3, hm4, hm5, hw]
  · -- `(e, m) = (25, 7)`: the word `1, 3, 4, 5`
    have h1 := hf 1 13 13 (by norm_num) (by decide) (by decide) (by decide)
    have h2 := hf 2 7 7 (by norm_num) (by decide) (by decide) (by decide)
    have h3 := hf 3 5 5 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := hf 4 4 4 (by norm_num) (by decide) (by decide) (by decide)
    have h5 := hf 5 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h6 := hf 6 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h7 := hf 7 2 2 (by norm_num) (by decide) (by decide) (by decide)
    have hp6 := hword.paired hodd (j := 6) (k := 7) (by decide) (by decide) rfl
    have hm1 := hmono' 1 2 (by decide) (by decide) (by decide)
    have hm2 := hmono' 2 3 (by decide) (by decide) (by decide)
    have hm3 := hmono' 3 4 (by decide) (by decide) (by decide)
    have hm4 := hmono' 4 5 (by decide) (by decide) (by decide)
    have hm5 := hmono' 5 6 (by decide) (by decide) (by decide)
    have hm6 := hmono' 6 7 (by decide) (by decide) (by decide)
    have hc7 := hmax 7 (by decide)
    have hw := hword (![1, 3, 4, 5]) (fun i => by fin_cases i <;> decide) (hdiv (by decide))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      at hw
    rw [show Finset.Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [hc7, h1, h2, h3, h4, h5, h6, h7, hp6, hm1, hm2, hm3, hm4, hm5, hm6, hw]
  · -- `(e, m) = (27, 6)`: the word `1, 2, 5, 6`
    have h1 := hmin 1 (by decide)
    have h2 := hmin 2 (by decide)
    have h3 := hf 3 5 5 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := hf 4 4 4 (by norm_num) (by decide) (by decide) (by decide)
    have h5 := hf 5 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h6 := hf 6 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have hm1 := hmono' 1 2 (by decide) (by decide) (by decide)
    have hm2 := hmono' 2 3 (by decide) (by decide) (by decide)
    have hm3 := hmono' 3 4 (by decide) (by decide) (by decide)
    have hm4 := hmono' 4 5 (by decide) (by decide) (by decide)
    have hm5 := hmono' 5 6 (by decide) (by decide) (by decide)
    have hc6 := hmax 6 (by decide)
    have hw := hword (![1, 2, 5, 6]) (fun i => by fin_cases i <;> decide) (hdiv (by decide))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      at hw
    rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [hc6, h1, h2, h3, h4, h5, h6, hm1, hm2, hm3, hm4, hm5, hw]
  · -- `(e, m) = (27, 7)`: the word `1, 2, 5, 6`
    have h1 := hmin 1 (by decide)
    have h2 := hmin 2 (by decide)
    have h3 := hf 3 5 5 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := hf 4 4 4 (by norm_num) (by decide) (by decide) (by decide)
    have h5 := hf 5 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h6 := hf 6 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h7 := hf 7 2 2 (by norm_num) (by decide) (by decide) (by decide)
    have hp7 := hword.paired hodd (j := 7) (k := 7) (by decide) (by decide) rfl
    have hm1 := hmono' 1 2 (by decide) (by decide) (by decide)
    have hm2 := hmono' 2 3 (by decide) (by decide) (by decide)
    have hm3 := hmono' 3 4 (by decide) (by decide) (by decide)
    have hm4 := hmono' 4 5 (by decide) (by decide) (by decide)
    have hm5 := hmono' 5 6 (by decide) (by decide) (by decide)
    have hm6 := hmono' 6 7 (by decide) (by decide) (by decide)
    have hc7 := hmax 7 (by decide)
    have hw := hword (![1, 2, 5, 6]) (fun i => by fin_cases i <;> decide) (hdiv (by decide))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      at hw
    rw [show Finset.Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [hc7, h1, h2, h3, h4, h5, h6, h7, hp7, hm1, hm2, hm3, hm4, hm5, hm6, hw]
  · -- `(e, m) = (27, 8)`: the word `2, 3, 4, 5`
    have h1 := hmin 1 (by decide)
    have h2 := hmin 2 (by decide)
    have h3 := hf 3 5 5 (by norm_num) (by decide) (by decide) (by decide)
    have h4 := hf 4 4 4 (by norm_num) (by decide) (by decide) (by decide)
    have h5 := hf 5 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h6 := hf 6 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h7 := hf 7 2 2 (by norm_num) (by decide) (by decide) (by decide)
    have h8 := hf 8 2 2 (by norm_num) (by decide) (by decide) (by decide)
    have hp6 := hword.paired hodd (j := 6) (k := 8) (by decide) (by decide) rfl
    have hp7 := hword.paired hodd (j := 7) (k := 7) (by decide) (by decide) rfl
    have hm1 := hmono' 1 2 (by decide) (by decide) (by decide)
    have hm2 := hmono' 2 3 (by decide) (by decide) (by decide)
    have hm3 := hmono' 3 4 (by decide) (by decide) (by decide)
    have hm4 := hmono' 4 5 (by decide) (by decide) (by decide)
    have hm5 := hmono' 5 6 (by decide) (by decide) (by decide)
    have hm6 := hmono' 6 7 (by decide) (by decide) (by decide)
    have hm7 := hmono' 7 8 (by decide) (by decide) (by decide)
    have hc8 := hmax 8 (by decide)
    have hw := hword (![2, 3, 4, 5]) (fun i => by fin_cases i <;> decide) (hdiv (by decide))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      at hw
    rw [show Finset.Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [hc8, h1, h2, h3, h4, h5, h6, h7, h8, hp6, hp7, hm1, hm2, hm3, hm4, hm5, hm6, hm7,
      hw]
  · -- `(e, m) = (45, 11)`: the word `2, 4, 7, 10`
    have h1 := hmin 1 (by decide)
    have h2 := hmin 2 (by decide)
    have h3 := hmin 3 (by decide)
    have h4 := hmin 4 (by decide)
    have h5 := hf 5 5 5 (by norm_num) (by decide) (by decide) (by decide)
    have h6 := hf 6 4 4 (by norm_num) (by decide) (by decide) (by decide)
    have h7 := hf 7 4 4 (by norm_num) (by decide) (by decide) (by decide)
    have h8 := hf 8 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h9 := hf 9 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h10 := hf 10 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have h11 := hf 11 3 3 (by norm_num) (by decide) (by decide) (by decide)
    have hm1 := hmono' 1 2 (by decide) (by decide) (by decide)
    have hm2 := hmono' 2 3 (by decide) (by decide) (by decide)
    have hm3 := hmono' 3 4 (by decide) (by decide) (by decide)
    have hm4 := hmono' 4 5 (by decide) (by decide) (by decide)
    have hm5 := hmono' 5 6 (by decide) (by decide) (by decide)
    have hm6 := hmono' 6 7 (by decide) (by decide) (by decide)
    have hm7 := hmono' 7 8 (by decide) (by decide) (by decide)
    have hm8 := hmono' 8 9 (by decide) (by decide) (by decide)
    have hm9 := hmono' 9 10 (by decide) (by decide) (by decide)
    have hm10 := hmono' 10 11 (by decide) (by decide) (by decide)
    have hc11 := hmax 11 (by decide)
    have hw := hword (![2, 4, 7, 10]) (fun i => by fin_cases i <;> decide) (hdiv (by decide))
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      at hw
    rw [show Finset.Icc 1 11 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [hc11, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hm1, hm2, hm3, hm4, hm5, hm6,
      hm7, hm8, hm9, hm10, hw]

end Erdos361.Row3
