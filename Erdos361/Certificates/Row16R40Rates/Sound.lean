module

public import Erdos361.Certificates.Row16R40Rates.Data
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Soundness of the compressed R40 pure-rate records -/

@[expose] public section

namespace Erdos361.Certificates.Row16R40Rates

open Row15Rates (Rate seats correction minCorrection highOK)

/-- The record for an arity in the R40 menu. -/
def rateAt (h : ℕ) : Rate := records[h - 3]?.getD ⟨NQ.ofNat 0, 0⟩

/-- The normalized rational mass allowed by the pure rate. -/
def rate (h : ℕ) : NQ := (rateAt h).cap

private theorem rateAt_ok {h : ℕ} (h₀ : 3 ≤ h) (h₁ : h ≤ 15) : rateOK h (rateAt h) = true := by
  have hi : h - 3 ∈ List.range 13 := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp records_ok (h - 3) hi
  change rateOK (h - 3 + 3) (rateAt h) = true at hh
  simpa only [Nat.sub_add_cancel h₀] using hh

private theorem correction_bounds (h e : ℕ) :
    minCorrection h ≤ correction h e ∧ correction h e ≤ 2 := by
  cases hh : Nat.beq (Nat.mod h 2) 0 <;> cases he : Nat.beq (Nat.mod e 2) 0 <;>
    simp [minCorrection, correction, hh, he]

private theorem seats_bound {e h m : ℕ} (hh : 0 < h) (he : 7 ≤ e) (hm : 1 ≤ m)
    (hrow : h * m + 2 + correction h e ≤ e + h) : m ≤ seats h e := by
  have hm' : (m - 1) * h + h = h * m := by
    calc
      _ = (m - 1 + 1) * h := by ring
      _ = _ := by rw [Nat.sub_add_cancel hm, Nat.mul_comm]
  have hc := (correction_bounds h e).2
  have heq : (m - 1) * h ≤ e - 2 - correction h e := by omega
  have := (Nat.le_div_iff_mul_le hh).mpr heq
  change m ≤ Nat.succ ((e - 2 - correction h e) / h)
  omega

/-- Outside the physical exceptions, the corrected Kneser rank gives the certified
rate. The direct-hit case at arity seven and order nine may use rank one. -/
theorem rank_le_rate {e h m : ℕ} (h₀ : 3 ≤ h) (h₁ : h ≤ 15)
    (he : 7 ≤ e) (hno : ¬ e ∣ 60) (hm : 1 ≤ m)
    (hphysical : physicalException h e = false) (h9 : h = 7 → e = 9 → m ≤ 1)
    (hrow : h * m + 2 + correction h e ≤ e + h) :
    (m : ℝ) ≤ (e : ℝ) * (rate h).val := by
  let R := rateAt h
  have hden : (0 : ℝ) < (rate h).den := Nat.cast_pos.mpr (rate h).den_pos
  rw [NQ.val, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, ← mul_div_assoc, le_div_iff₀ hden]
  suffices hcross : m * R.cap.den ≤ e * R.cap.num by exact_mod_cast hcross
  obtain ⟨hsmall, hlarge⟩ := Bool.and_eq_true_iff.mp (rateAt_ok h₀ h₁)
  by_cases hR : R.firstLarge ≤ e
  · obtain ⟨hSlope, hStart⟩ := Bool.and_eq_true_iff.mp hlarge
    have hs : R.cap.den ≤ h * R.cap.num := Nat.ble_eq.mp hSlope
    have ht : (h - 2 - minCorrection h) * R.cap.den ≤
        R.firstLarge * (h * R.cap.num - R.cap.den) := Nat.ble_eq.mp hStart
    obtain ⟨hmin, hmax⟩ := correction_bounds h e
    have hrow' : h * m ≤ e + (h - 2 - minCorrection h) := by omega
    have hscaled : h * (m * R.cap.den) ≤ h * (e * R.cap.num) := by
      calc
        _ = (h * m) * R.cap.den := by ring
        _ ≤ (e + (h - 2 - minCorrection h)) * R.cap.den := Nat.mul_le_mul_right _ hrow'
        _ = e * R.cap.den + (h - 2 - minCorrection h) * R.cap.den := by rw [Nat.add_mul]
        _ ≤ e * R.cap.den + e * (h * R.cap.num - R.cap.den) :=
          Nat.add_le_add_left (ht.trans (Nat.mul_le_mul_right _ hR)) _
        _ = _ := by rw [← Nat.mul_add, Nat.add_sub_of_le hs]; ring
    exact Nat.le_of_mul_le_mul_left hscaled (by omega)
  · have he' : e ∈ List.range' 7 (R.firstLarge - 7) :=
      List.mem_range'.mpr ⟨e - 7, by omega, by omega⟩
    have hc := List.all_eq_true.mp hsmall e he'
    have hd : (60 % e == 0) = false := Bool.eq_false_iff.mpr
      (fun hh => hno (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh)))
    have hbound : cond (h == 7 && e == 9) 1 (seats h e) * R.cap.den ≤ e * R.cap.num := by
      unfold lowOK at hc
      rw [hd, hphysical, Bool.false_or, Bool.false_or] at hc
      exact Nat.ble_eq.mp hc
    by_cases hHit : (h == 7 && e == 9) = true
    · have hEq := Bool.and_eq_true_iff.mp hHit
      rw [hHit, Bool.cond_true] at hbound
      exact (Nat.mul_le_mul_right _ (h9 (Nat.beq_eq.mp hEq.1) (Nat.beq_eq.mp hEq.2))).trans hbound
    · rw [Bool.eq_false_iff.mpr hHit, Bool.cond_false] at hbound
      exact (Nat.mul_le_mul_right _ (seats_bound (by omega) he hm hrow)).trans hbound

end Erdos361.Certificates.Row16R40Rates
