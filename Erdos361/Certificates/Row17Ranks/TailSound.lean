module

public import Erdos361.Certificates.Row17Ranks.TailData
public import Erdos361.UpperBound.General.RankBreakpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The checked repeat thresholds and peak comparison -/

@[expose] public section

namespace Erdos361.Certificates.Row17Ranks

/-- A checked threshold gives a repeated-rank hit at every relevant divisor of a large order. -/
theorem repeatOK_sound {h e d j : ℕ} {q : NQ} (hOK : repeatOK h q = true)
    (he : 21 ≤ e) (hodd : Odd e) (hd₁ : 1 < d) (hde : d ∣ e) (hd60 : ¬ d ∣ 60)
    (hj : (q.val : ℝ) ≤ (j : ℝ) / e) : halfSupportRank e d ≤ h * (j * d / e) := by
  obtain ⟨hjoin, hsmall⟩ := Bool.and_eq_true_iff.mp hOK
  obtain ⟨hh, hbound⟩ := Bool.and_eq_true_iff.mp hjoin
  have hh₀ := Nat.blt_eq.mp hh
  have hjQ : q.val ≤ (j : ℚ) / e := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_natCast] using hj
  apply halfSupportRank_le_repeat_of_classBreakpoint (n := 60) (E₀ := 21) (M := 21) (θ := q.val)
    dvd_rfl (by decide) le_rfl he hodd hd₁ hde hd60 hh₀ _ _ hjQ
  · intro r hr ho hno
    have hr' := Finset.mem_Icc.mp hr
    have hmem : r ∈ List.range' 2 20 := List.mem_range'.mpr ⟨r - 2, by omega, by omega⟩
    have hc := List.all_eq_true.mp hsmall r hmem
    have hoddFlag : Nat.beq (Nat.mod r 2) 0 = false := by
      cases hb : Nat.beq (Nat.mod r 2) 0
      · rfl
      · have hdvd := Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hb)
        exact ((Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hdvd)).elim
    have hdivFlag : Nat.beq (Nat.mod 60 r) 0 = false := by
      cases hb : Nat.beq (Nat.mod 60 r) 0
      · rfl
      · exact (hno (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hb))).elim
    simp only [hoddFlag, hdivFlag, Bool.false_or] at hc
    have hc' : ((r - 1) / 2 + h - 1) / h * q.den ≤ r * q.num := Nat.ble_eq.mp hc
    have hr₀ : (0 : ℚ) < r := Nat.cast_pos.mpr (by omega)
    have hden : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
    rw [NQ.val, div_le_div_iff₀ hr₀ hden, mul_comm (q.num : ℚ)]
    exact_mod_cast hc'
  · have hc := (NQ.le_iff _ _).mp hbound
    have hden : 0 < Nat.mul 2 h := Nat.mul_pos (by decide : 0 < 2) hh₀
    rw [NQ.val_add, NQ.val_ofFrac 1 hden,
      NQ.val_ofFrac _ (by decide : 0 < 21)] at hc
    change 1 / ((2 * h : ℕ) : ℚ) + 1 / 21 ≤ q.val at hc
    push_cast at hc
    exact hc

private theorem peakOK_sound {s b : NQ} (h : peakOK s b = true) :
    (s.val : ℝ) / 501 + 22 / 63 * s.val - peakCharge.val - (8 / 63) * (13 / 48) ≤ b.val := by
  have hq := (NQ.le_iff _ _).mp h
  rw [NQ.val_add, NQ.val_divNat, NQ.val_mul, NQ.val_add, NQ.val_add, NQ.val_mul] at hq
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  norm_num [NQ.val_ofFrac] at hr
  linarith

/-- The envelope at its maximizing rank knot is below the benchmark over the whole cutoff band. -/
theorem peak_bound {s : ℝ} (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5) :
    s / 501 + 22 / 63 * s - peakCharge.val - (8 / 63) * (13 / 48) ≤ (3 * s - 1 / 2) / 7 := by
  have hlo := peakOK_sound peakLow_ok
  have hhi := peakOK_sound peakHigh_ok
  norm_num [NQ.val_ofFrac] at hlo hhi
  rcases le_total 0 (1 / 501 + 22 / 63 - 3 / 7 : ℝ) with h | h
  · have hmul := mul_le_mul_of_nonneg_left hs₁ h
    linarith
  · have hmul := mul_le_mul_of_nonpos_left hs₀ h
    linarith

end Erdos361.Certificates.Row17Ranks
