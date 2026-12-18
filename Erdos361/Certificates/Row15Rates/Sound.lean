module

public import Erdos361.Certificates.Row15Rates.Data
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the finite and analytic Row 15 rank checks -/

@[expose] public section

namespace Erdos361.Certificates.Row15Rates

/-- The order-seven exceptions use the physical bound in the main row proof. -/
theorem physicalException_iff {h e : ℕ} : physicalException h e = true ↔
    e = 7 ∧ (h = 4 ∨ h = 5) := by
  simp only [physicalException, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]

/-- The two order-nine cases use the already checked direct hits. -/
theorem orderNineException_iff {h e : ℕ} : orderNineException h e = true ↔
    e = 9 ∧ (h = 6 ∨ h = 7) := by
  simp only [orderNineException, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq]

private theorem correction_bounds (h e : ℕ) : minCorrection h ≤ correction h e ∧ correction h e ≤ 2 := by
  cases hh : Nat.beq (Nat.mod h 2) 0 <;> cases he : Nat.beq (Nat.mod e 2) 0 <;>
    simp [minCorrection, correction, hh, he]

private theorem rateAt_ok {h : ℕ} (hl : 4 ≤ h) (hu : h ≤ 20) : rateOK h (rateAt h) = true := by
  let i := h - 4
  have hi : i ∈ List.range 17 := List.mem_range.mpr (by dsimp [i]; omega)
  have hc := List.all_eq_true.mp rateData_ok i hi
  change rateOK (4 + i) (rateData[i]?.getD ⟨NQ.ofNat 0, 0⟩) = true at hc
  rwa [show 4 + i = h by dsimp [i]; omega] at hc

private theorem le_mul_rho {h e m : ℕ} (hbound : m * (rho h).den ≤ e * (rho h).num) :
    (m : ℝ) ≤ e * (rho h).val := by
  have hden : (0 : ℝ) < (rho h).den := Nat.cast_pos.mpr (rho h).den_pos
  rw [NQ.val, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, ← mul_div_assoc, le_div_iff₀ hden]
  exact_mod_cast hbound

/-- Every supported rate is at least the asymptotic rank proportion `1/h`. -/
theorem one_div_le_rate {h : ℕ} (hl : 4 ≤ h) (hu : h ≤ 20) :
    (1 : ℝ) / h ≤ (rho h).val := by
  obtain ⟨_, hlarge⟩ := Bool.and_eq_true_iff.mp (rateAt_ok hl hu)
  obtain ⟨hslope, _⟩ := Bool.and_eq_true_iff.mp hlarge
  have hnum : 1 * (rho h).den ≤ h * (rho h).num := by simpa [rho] using Nat.ble_eq.mp hslope
  have hratio := le_mul_rho hnum
  rw [div_le_iff₀ (Nat.cast_pos.mpr (show 0 < h by omega)), mul_comm]
  simpa using hratio

private theorem seat_bound {h e m : ℕ} (hh : 0 < h) (he : 7 ≤ e) (hm : 1 ≤ m)
    (hrow : h * m + 2 + correction h e ≤ e + h) : m ≤ seats h e := by
  have hm' : (m - 1) * h + h = h * m := by
    calc
      _ = (m - 1 + 1) * h := by ring
      _ = _ := by rw [Nat.sub_add_cancel hm, Nat.mul_comm]
  have hf := (correction_bounds h e).2
  have hprod : (m - 1) * h ≤ e - 2 - correction h e := by omega
  have hn := (Nat.le_div_iff_mul_le hh).mpr hprod
  change m ≤ Nat.succ ((e - 2 - correction h e) / h)
  omega

/-- For an ordinary arity/order case the checked rate bounds any rank satisfying the
Kneser inequality with its parity correction, including the two order-nine reductions. -/
theorem rank_le_rate {h e m : ℕ} (hl : 4 ≤ h) (hu : h ≤ 20) (he : 7 ≤ e)
    (hm : 1 ≤ m) (hno : ¬ e ∣ 60) (hphys : physicalException h e = false)
    (h9 : orderNineException h e = true → m ≤ 1)
    (hrow : h * m + 2 + correction h e ≤ e + h) : (m : ℝ) ≤ e * (rho h).val := by
  let c := rateAt h
  obtain ⟨hsmall, hlarge⟩ := Bool.and_eq_true_iff.mp (rateAt_ok hl hu)
  apply le_mul_rho
  change m * c.cap.den ≤ e * c.cap.num
  by_cases hlargeOrder : c.firstLarge ≤ e
  · obtain ⟨hslope, hstart⟩ := Bool.and_eq_true_iff.mp hlarge
    have hs : c.cap.den ≤ h * c.cap.num := Nat.ble_eq.mp hslope
    have hstart' : (h - 2 - minCorrection h) * c.cap.den ≤
        c.firstLarge * (h * c.cap.num - c.cap.den) := Nat.ble_eq.mp hstart
    have hmin := (correction_bounds h e).1
    have hmax := (correction_bounds h e).2
    have hrow' : h * m ≤ e + (h - 2 - minCorrection h) := by omega
    have hscaled : h * (m * c.cap.den) ≤ h * (e * c.cap.num) := by
      calc
        _ = (h * m) * c.cap.den := by ring
        _ ≤ (e + (h - 2 - minCorrection h)) * c.cap.den := Nat.mul_le_mul_right _ hrow'
        _ = e * c.cap.den + (h - 2 - minCorrection h) * c.cap.den := Nat.add_mul _ _ _
        _ ≤ e * c.cap.den + e * (h * c.cap.num - c.cap.den) :=
          Nat.add_le_add_left (hstart'.trans (Nat.mul_le_mul_right _ hlargeOrder)) _
        _ = e * (c.cap.den + (h * c.cap.num - c.cap.den)) := (Nat.mul_add _ _ _).symm
        _ = _ := by rw [Nat.add_sub_of_le hs]; ring
    exact Nat.le_of_mul_le_mul_left hscaled (by omega)
  · have hemem : e ∈ List.range' 7 (c.firstLarge - 7) :=
      List.mem_range'.mpr ⟨e - 7, by omega, by omega⟩
    have hc : lowOK h e c = true := List.all_eq_true.mp hsmall e hemem
    have hmod : Nat.beq (Nat.mod 60 e) 0 = false := by
      cases h : Nat.beq (Nat.mod 60 e) 0
      · rfl
      · exact (hno (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp h))).elim
    unfold lowOK at hc
    simp only [hmod, hphys, Bool.false_or] at hc
    have hfinal := Nat.ble_eq.mp hc
    cases hz : orderNineException h e
    · rw [hz] at hfinal
      exact (Nat.mul_le_mul_right _ (seat_bound (by omega) he hm hrow)).trans hfinal
    · rw [hz] at hfinal
      exact (Nat.mul_le_mul_right _ (h9 hz)).trans hfinal

end Erdos361.Certificates.Row15Rates
