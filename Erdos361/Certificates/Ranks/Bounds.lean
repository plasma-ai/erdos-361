module

public import Erdos361.Certificates.Ranks.Sound
import Mathlib.Tactic.Linarith

/-! # The real rank bounds from the checked affine inequalities -/

@[expose] public section

namespace Erdos361.Certificates.Ranks

private theorem witnessesOK_find {check : ℕ → ℕ → Witness → Bool} {e start m : ℕ}
    {ws : List Witness} (h : witnessesOK check e start ws = true) (hstart : start ≤ m)
    (hm : m ≤ (e - 1) / 2) : ∃ w, check e m w = true := by
  induction ws generalizing start with
  | nil =>
    simp only [witnessesOK, Nat.beq_eq, Nat.sub_eq, Nat.succ_eq_add_one] at h
    change start = (e - 1) / 2 + 1 at h
    omega
  | cons w ws ih =>
    have ⟨hw, ht⟩ := Bool.and_eq_true_iff.mp h
    by_cases hs : start = m
    · exact ⟨w, hs ▸ hw⟩
    · exact ih ht (by omega)

/-- Lookup by an order's offset in a checked chunk gives a witness for each support size. -/
theorem ordersOK_find {check : ℕ → ℕ → Witness → Bool} {modulus first i m : ℕ}
    {chunk : List (List Witness)} (hok : ordersOK check modulus first chunk = true)
    (hi : i < chunk.length) (hd : ¬(first + 2 * i) ∣ modulus)
    (hm : m ≤ (first + 2 * i - 1) / 2) : ∃ w, check (first + 2 * i) m w = true := by
  induction chunk generalizing first i with
  | nil => simp at hi
  | cons ws chunk ih =>
    have ⟨hw, ht⟩ := Bool.and_eq_true_iff.mp hok
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero] at hd hm ⊢
      cases h : Nat.beq (Nat.mod modulus first) 0 with
      | false => exact witnessesOK_find (by simpa [h] using hw) (Nat.zero_le _) hm
      | true => exact (hd (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp h))).elim
    | succ i =>
      rw [show first + 2 * (i + 1) = (first + 2) + 2 * i by omega] at hd hm ⊢
      exact ih ht (by simpa using hi) hd hm

/-- A checked row 13 witness bounds the finite-order normalized profile. -/
theorem row13OK_sound {e m : ℕ} {c L : ℝ} {z : ℕ → ℝ} {w : Witness}
    (he : 0 < e) (hc : 0 ≤ c) (hL : 17 * c / 12 ≤ L) (hz : RankCosts 30 e m L z)
    (hw : row13OK e m w = true) :
    (m + 1 : ℝ) * c - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * (95 / 396) * c := by
  cases h : credit 30 e m w with
  | none => simp [row13OK, h] at hw
  | some weight =>
    simp only [row13OK, h] at hw
    have hraw := capOK_sound hw
    norm_num [NQ.val_ofFrac, NQ.val_ofNat] at hraw
    have hscaled := mul_le_mul_of_nonneg_right hraw hc
    have hcharge := credit_sound he hz h
    have hnonneg : (0 : ℝ) ≤ weight.val := by exact_mod_cast weight.val_nonneg
    have hbudget := mul_le_mul_of_nonneg_right hL hnonneg
    nlinarith only [hscaled, hbudget, hcharge]

/-- A checked row 10 witness bounds the finite-order ramp at every cutoff in the strip. -/
theorem row10OK_sound {e m : ℕ} {c L : ℝ} {z : ℕ → ℝ} {w : Witness}
    (he : 0 < e) (hlo : 9 / 22 ≤ c) (hhi : c ≤ 17 / 36) (hL : 29 / 50 ≤ L)
    (hz : RankCosts 6 e m L z) (hw : row10OK e m w = true) :
    (m + 1 : ℝ) * c - 2 / 25 - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * (2 * c - 1 / 4) / 5 := by
  cases h : credit 6 e m w with
  | none => simp [row10OK, h] at hw
  | some weight =>
    simp only [row10OK, h, Bool.and_eq_true_iff] at hw
    have hleft := capOK_sound hw.1
    have hright := capOK_sound hw.2
    norm_num [NQ.val_ofFrac] at hleft hright
    have hcharge := credit_sound he hz h
    have hnonneg : (0 : ℝ) ≤ weight.val := by exact_mod_cast weight.val_nonneg
    have hbudget := mul_le_mul_of_nonneg_right hL hnonneg
    rcases le_total 0 ((m + 1 : ℝ) - 2 * e / 5) with hslope | hslope
    · have hstep := mul_le_mul_of_nonneg_left hhi hslope
      nlinarith only [hright, hstep, hbudget, hcharge]
    · have hstep := mul_le_mul_of_nonpos_left hlo hslope
      nlinarith only [hleft, hstep, hbudget, hcharge]

end Erdos361.Certificates.Ranks
