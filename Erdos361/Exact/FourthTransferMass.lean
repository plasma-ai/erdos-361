module

public import Erdos361.Exact.FourthTransferDefs
public import Erdos361.Exact.FourthProfileDefs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The limiting mass of a competitive fourth-band prefix -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- At the left end the plateau count suffices and at the right
end the active interval suffices. The prime floor losses disappear
after division by the target. -/
theorem fourth_need_limit {U : Ultrafilter ℕ} {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    {s l b : ℝ} {p : ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 s)) (hc : FourthCase U p l b)
    (hneed : ∀ᶠ n in U, FourthNeed p s l b (M n) n (A n)) :
    0 < fourthProfileMass s p l b ∧
      ∃ f : ℕ → ℝ, Tendsto f U (𝓝 (fourthProfileMass s p l b)) ∧
        ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
  rcases le_or_gt s l with hl | hl
  · have hm : fourthProfileMass s p l b = 1 / 30 := by
      rcases hl.lt_or_eq with h | h
      · simp only [fourthProfileMass, ite_eq_left h]
      rw [h]
      rcases hc with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;>
        norm_num [fourthProfileMass]
    rw [hm]
    refine ⟨by norm_num, fun n => ((n / 30 : ℕ) : ℝ) / n, ?_, ?_⟩
    · simpa using (final_ratio_limit (i := 1) (j := 30) (by decide)).mono_left hU
    · filter_upwards [hneed] with n hn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hn.1 hl)) (Nat.cast_nonneg n)
  rcases le_or_gt b s with hb | hb
  · have hm : fourthProfileMass s p l b = s - 1 / 5 := by
      rcases hb.lt_or_eq with h | h
      · simp only [fourthProfileMass, ite_eq_right hl.le.not_gt, ite_eq_left h]
      rw [← h]
      rcases hc with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;>
        norm_num [fourthProfileMass]
    have hpos : 1 / 5 < b := by
      rcases hc with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> norm_num
    have hv : Tendsto (fun n : ℕ => ((n / 5 : ℕ) : ℝ) / n) U (𝓝 (1 / 5)) := by
      simpa using (final_ratio_limit (i := 1) (j := 5) (by decide)).mono_left hU
    rw [hm]
    refine ⟨sub_pos.mpr (hpos.trans_le hb), _, hM.sub hv, ?_⟩
    filter_upwards [hneed] with n hn
    rw [sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_iff_le_add.mp (hn.2.1 hb))
      (Nat.cast_nonneg n)
  have hp : 1 < p ∧ p ≠ 9 ∧ 0 < (3 * s - 3 / ((p : ℝ) - 1)) / p := by
    rcases hc with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;>
      norm_num <;> linarith
  have hv : Tendsto (fun n : ℕ => ((n / (p - 1) : ℕ) : ℝ) / n) U (𝓝 (1 / ((p : ℝ) - 1))) := by
    simpa only [one_mul, Nat.cast_one, Nat.cast_sub hp.1.le] using
      (final_ratio_limit (i := 1) (j := p - 1) (by omega)).mono_left hU
  have hf := (((hM.const_mul 3).sub (hv.const_mul 3)).sub
    ((tendsto_const_div_atTop_nhds_zero_nat (200 : ℝ)).mono_left hU)).div_const (p : ℝ)
  rw [sub_zero, show 3 * (1 / ((p : ℝ) - 1)) = 3 / ((p : ℝ) - 1) by
    rw [← mul_div_assoc, mul_one]] at hf
  simp only [fourthProfileMass, ite_eq_right hl.le.not_gt, ite_eq_right hb.le.not_gt,
    ite_eq_right hp.2.1]
  refine ⟨hp.2.2, _, hf, ?_⟩
  filter_upwards [hneed, hU (eventually_gt_atTop 0)] with n hn hn₀
  have hs : 3 * (M n : ℝ) ≤ (p : ℝ) * (A n).card + 3 * ((n / (p - 1) : ℕ) : ℝ) + 200 := by
    exact_mod_cast hn.2.2 hl hb
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hp', mul_comm _ (p : ℝ), ← mul_le_mul_iff_left₀ hn']
  simp only [mul_assoc, sub_mul, div_mul_cancel₀ _ hn'.ne']
  linarith only [hs]

end Erdos361.Reciprocal
