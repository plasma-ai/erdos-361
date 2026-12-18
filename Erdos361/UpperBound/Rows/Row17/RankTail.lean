module

public import Erdos361.Certificates.Ranks.Sound
import Erdos361.Certificates.Row17Ranks.TailSound
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The large-order rank bound for Row 17 -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Row17

open Certificates (NQ)
open Certificates.Ranks (RankCosts)
open Certificates.Row17Ranks

private theorem divisor_one_lt {e d : ℕ} (he : 0 < e) (hde : d ∣ e) (hd60 : ¬ d ∣ 60) :
    1 < d := by
  have hd₀ := Nat.pos_of_dvd_of_pos hde he
  have hd₁ : d ≠ 1 := by rintro rfl; exact hd60 (one_dvd 60)
  omega

private theorem pair_of_pivot {e d j k : ℕ} (he : 501 ≤ e) (hodd : Odd e) (hde : d ∣ e)
    (hd60 : ¬ d ∣ 60) (hpair : j + k = (4 * e + 6) / 7) :
    halfSupportRank e d ≤ j * d / e + k * d / e := by
  obtain ⟨v, hv⟩ := Odd.of_dvd_nat hodd hde
  have hshare : 4 * e ≤ 7 * (j + k) := by omega
  have hd₁ := divisor_one_lt (by omega) hde hd60
  by_cases hd : 9 ≤ d
  · exact halfSupportRank_le_pair_of_fiveNinths (by omega) hd (by omega)
  · have hdSmall : d = 3 ∨ d = 5 ∨ d = 7 := by omega
    rcases hdSmall with rfl | rfl | rfl
    · exact (hd60 (by decide)).elim
    · exact (hd60 (by decide)).elim
    · apply halfSupportRank_le_pair_of_threshold (by omega)
      rw [halfSupportRank, ite_eq_right (by omega : 7 ≠ e)]
      omega

private noncomputable def charge (θ c t : ℝ) : ℝ := if θ ≤ t then c else 0

private noncomputable def step (t : ℝ) : ℝ :=
  charge (1 / 7) (13 / 144) t + charge (2 / 13) (13 / 720) t +
    charge (2 / 11) (13 / 480) t + charge (2 / 9) (13 / 288) t

private theorem charge_nonneg {θ c t : ℝ} (hc : 0 ≤ c) : 0 ≤ charge θ c t := by
  unfold charge
  split_ifs <;> positivity

private theorem step_nonneg (t : ℝ) : 0 ≤ step t := by
  unfold step
  exact add_nonneg (add_nonneg (add_nonneg (charge_nonneg (by norm_num))
    (charge_nonneg (by norm_num))) (charge_nonneg (by norm_num))) (charge_nonneg (by norm_num))

private theorem repeatCost {e m j h : ℕ} {q : NQ} {z : ℕ → ℝ} (he : 501 ≤ e) (hodd : Odd e)
    (hz : RankCosts 60 e m (13 / 24) z) (hj : j ∈ Finset.Icc 1 m) (hh : 0 < h)
    (hOK : repeatOK h q = true) (hcut : (q.val : ℝ) ≤ (j : ℝ) / e) :
    (13 / 24 : ℝ) / h ≤ z j := by
  have hj' := Finset.mem_Icc.mp hj
  rw [div_le_iff₀ (Nat.cast_pos.mpr hh), mul_comm]
  exact hz.single j hj'.1 hj'.2 h hh fun d hd hd60 => by
    rw [Certificates.Ranks.threshold_eq]
    exact repeatOK_sound hOK (by omega) hodd (divisor_one_lt (by omega) hd hd60) hd hd60 hcut

private theorem step_le {e m j : ℕ} {z : ℕ → ℝ} (he : 501 ≤ e) (hodd : Odd e)
    (hz : RankCosts 60 e m (13 / 24) z) (hj : j ∈ Finset.Icc 1 m) : step ((j : ℝ) / e) ≤ z j := by
  let t : ℝ := (j : ℝ) / e
  change step t ≤ z j
  by_cases h₃ : 2 / 9 ≤ t
  · have h₄ : 2 / 11 ≤ t := le_trans (by norm_num) h₃
    have h₅ : 2 / 13 ≤ t := le_trans (by norm_num) h₄
    have h₆ : 1 / 7 ≤ t := le_trans (by norm_num) h₅
    have hz₃ := repeatCost he hodd hz hj (by decide) repeat3_ok (by simpa [NQ.val_ofFrac] using h₃)
    simp only [step, charge, ite_eq_left h₆, ite_eq_left h₅, ite_eq_left h₄, ite_eq_left h₃]
    norm_num at hz₃
    linarith only [hz₃]
  by_cases h₄ : 2 / 11 ≤ t
  · have h₅ : 2 / 13 ≤ t := le_trans (by norm_num) h₄
    have h₆ : 1 / 7 ≤ t := le_trans (by norm_num) h₅
    have hz₄ := repeatCost he hodd hz hj (by decide) repeat4_ok (by simpa [NQ.val_ofFrac] using h₄)
    simp only [step, charge, ite_eq_left h₆, ite_eq_left h₅, ite_eq_left h₄, ite_eq_right h₃, add_zero]
    norm_num at hz₄
    linarith only [hz₄]
  by_cases h₅ : 2 / 13 ≤ t
  · have h₆ : 1 / 7 ≤ t := le_trans (by norm_num) h₅
    have hz₅ := repeatCost he hodd hz hj (by decide) repeat5_ok (by simpa [NQ.val_ofFrac] using h₅)
    simp only [step, charge, ite_eq_left h₆, ite_eq_left h₅, ite_eq_right h₄, ite_eq_right h₃, add_zero]
    norm_num at hz₅
    linarith only [hz₅]
  by_cases h₆ : 1 / 7 ≤ t
  · have hz₆ := repeatCost he hodd hz hj (by decide) repeat6_ok (by simpa [NQ.val_ofFrac] using h₆)
    simp only [step, charge, ite_eq_left h₆, ite_eq_right h₅, ite_eq_right h₄, ite_eq_right h₃, add_zero]
    norm_num at hz₆
    linarith only [hz₆]
  simpa only [step, charge, ite_eq_right h₆, ite_eq_right h₅, ite_eq_right h₄, ite_eq_right h₃, add_zero] using hz.nonneg j

private theorem charge_sum_le {e u : ℕ} (he : 0 < e) {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 ≤ c) :
    c * ((u : ℝ) / e - θ) ≤ (∑ j ∈ Finset.Icc 1 u, charge θ c ((j : ℝ) / e)) / e := by
  classical
  let I := Finset.Icc 1 u
  let F := I.filter fun j : ℕ => θ ≤ (j : ℝ) / e
  let G := I.filter fun j : ℕ => ¬ θ ≤ (j : ℝ) / e
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hsub : G ⊆ Finset.Icc 1 ⌊θ * e⌋₊ := by
    intro j hj
    obtain ⟨hjI, hjθ⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjI).1,
      Nat.le_floor ((div_lt_iff₀ heR).mp (lt_of_not_ge hjθ)).le⟩
  have hg := Finset.card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hg
  have hbound : (G.card : ℝ) ≤ θ * e :=
    (Nat.cast_le.mpr hg).trans (Nat.floor_le (mul_nonneg hθ heR.le))
  have hsplit : F.card + G.card = u := by
    change (I.filter _).card + (I.filter _).card = u
    rw [Finset.card_filter_add_card_filter_not]
    simp [I, Nat.card_Icc]
  have hsplitR : (F.card : ℝ) + G.card = u := by exact_mod_cast hsplit
  have hcount : (u : ℝ) - θ * e ≤ F.card := by linarith only [hsplitR, hbound]
  have hdiv := (div_le_div_iff_of_pos_right heR).mpr hcount
  rw [sub_div, mul_div_cancel_right₀ _ heR.ne'] at hdiv
  have hmul := mul_le_mul_of_nonneg_left hdiv hc
  change _ ≤ (∑ j ∈ I, if θ ≤ (j : ℝ) / e then c else 0) / e
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change _ ≤ ((F.card : ℝ) * c) / e
  rw [mul_comm (F.card : ℝ) c, mul_div_assoc]
  exact hmul

private theorem charge_sum_nonneg {e u : ℕ} {θ c : ℝ} (hc : 0 ≤ c) :
    0 ≤ (∑ j ∈ Finset.Icc 1 u, charge θ c ((j : ℝ) / e)) / e :=
  div_nonneg (Finset.sum_nonneg fun _ _ => charge_nonneg hc) (Nat.cast_nonneg e)

private theorem step_sum_le {e u : ℕ} {s : ℝ} (he : 0 < e) (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5) :
    (peakCharge.val : ℝ) + (13 / 24 - s) * ((u : ℝ) / e - 2 / 9) ≤
      (∑ j ∈ Finset.Icc 1 u, step ((j : ℝ) / e)) / e := by
  let x : ℝ := (u : ℝ) / e
  let I := Finset.Icc 1 u
  have h₆ := charge_sum_le (u := u) (θ := 1 / 7) (c := 13 / 144) he (by norm_num) (by norm_num)
  have h₅ := charge_sum_le (u := u) (θ := 2 / 13) (c := 13 / 720) he (by norm_num) (by norm_num)
  have h₄ := charge_sum_le (u := u) (θ := 2 / 11) (c := 13 / 480) he (by norm_num) (by norm_num)
  change _ ≤ (∑ j ∈ I, step ((j : ℝ) / e)) / e
  simp only [step, Finset.sum_add_distrib, add_div]
  norm_num [peakCharge, NQ.val_add, NQ.val_ofFrac]
  by_cases hx : x ≤ 2 / 9
  · have h₃ := charge_sum_nonneg (e := e) (u := u) (θ := 2 / 9) (c := 13 / 288) (by norm_num)
    have hslope : 0 ≤ 13 / 24 - s - 13 / 96 := by linarith only [hs₁]
    have hprod := mul_nonneg hslope (sub_nonneg.mpr hx)
    dsimp only [x] at hprod
    nlinarith only [h₆, h₅, h₄, h₃, hprod]
  · have h₃ := charge_sum_le (u := u) (θ := 2 / 9) (c := 13 / 288) he (by norm_num) (by norm_num)
    have hslope : 0 ≤ 13 / 72 - (13 / 24 - s) := by linarith only [hs₀]
    have hprod := mul_nonneg hslope (sub_nonneg.mpr (le_of_not_ge hx))
    dsimp only [x] at hprod
    nlinarith only [h₆, h₅, h₄, h₃, hprod]

/-- For orders at least 501, count unpaired ranks at the four repeat thresholds.
The normalized score is bounded by its value at the fourth threshold. -/
theorem rank_tail_bound {e m : ℕ} {s P : ℝ} {z : ℕ → ℝ} (he : 501 ≤ e) (hodd : Odd e)
    (hm : m ≤ (e - 1) / 2) (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5)
    (hz : RankCosts 60 e m (13 / 24) z)
    (hpack : (e : ℝ) * P ≤ (m + 1 : ℝ) * s - ∑ j ∈ Finset.Icc 1 m, z j) :
    P ≤ (3 * s - 1 / 2) / 7 := by
  let p := (4 * e + 6) / 7
  let u := unpairedRankCount m p
  let x : ℝ := (u : ℝ) / e
  let f (j : ℕ) : ℝ := step ((j : ℝ) / e)
  have he₀ : 0 < e := by omega
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he₀
  have hp : m + 1 ≤ p := by dsimp [p]; omega
  have hp₀ : 7 * p ≤ 4 * e + 6 := by dsimp [p]; omega
  have hpR : (p : ℝ) - 1 ≤ (4 / 7 : ℝ) * e := by
    have h : 7 * (p : ℝ) ≤ 4 * (e : ℝ) + 6 := by exact_mod_cast hp₀
    linarith only [h]
  have hu : u ≤ m := min_le_left _ _
  have hs : (13 / 48 : ℝ) ≤ s := by linarith only [hs₀]
  have hmass : (e : ℝ) * P ≤ s - 0 + ∑ j ∈ Finset.Icc 1 m, (s - z j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    linarith only [hpack]
  have hpair (j : ℕ) (hj : j ∈ Finset.Icc 1 m) (k : ℕ) (hk : k ∈ Finset.Icc 1 m)
      (hjk : j + k = p) : (13 / 24 : ℝ) ≤ z j + z k := by
    obtain ⟨hj₀, hj₁⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hk₀, hk₁⟩ := Finset.mem_Icc.mp hk
    exact hz.pair j k hj₀ hj₁ hk₀ hk₁ fun d hd hd60 => by
      rw [Certificates.Ranks.threshold_eq]
      exact pair_of_pivot he hodd hd hd60 hjk
  have hraw := labelMass_le_rankEnvelope (ell := 13 / 24) z f hp (fun j _ => hz.nonneg j)
    (fun j hj => step_le he hodd hz ((Finset.Icc_subset_Icc le_rfl hu) hj)) hpair hmass
  have hf (j : ℕ) : 0 ≤ f j := step_nonneg _
  simp_rw [max_eq_right (hf _), max_eq_right (by norm_num : (0 : ℝ) ≤ (13 / 24) / 2)] at hraw
  have hscore := step_sum_le (u := u) he₀ hs₀ hs₁
  have hintegral : (∑ j ∈ Finset.Icc 1 u, (s - f j)) / e ≤
      x * s - peakCharge.val - (13 / 24 - s) * (x - 2 / 9) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
      sub_div, mul_comm (u : ℝ) s, mul_div_assoc, mul_comm s]
    linarith only [hscore]
  obtain ⟨_, _, hcap⟩ := labelMass_le_integralRankEnvelope
    (E₀ := 501) (Q := p) (ell := 13 / 24) (a₀ := 0) (β := 4 / 7)
    (by decide) he hp hpR (by norm_num) (by linarith only [hs]) hintegral hraw
  apply le_trans _ (peak_bound hs₀ hs₁)
  change P ≤ s / 501 + 22 / 63 * s - peakCharge.val - (8 / 63) * (13 / 48)
  change P ≤ (s - 0) / 501 + (x * s - peakCharge.val - (13 / 24 - s) * (x - 2 / 9)) +
    (4 / 7 - 2 * x) * (s - (13 / 24) / 2) at hcap
  nlinarith only [hcap]

end Erdos361.Row17
