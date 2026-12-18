module

public import Erdos361.Exact.OuterProfileData
import Erdos361.UpperBound.Outer.Bands.ReserveArithmetic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Composite orders of two-label rows below one sixth -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The larger factor of a composite order divides both the target and
the coefficient of its unit label. Only order nine can have larger
factor three. -/
private theorem outer_two_factor {k e l n : ℕ} {u : ZMod e} (hk : 6 ≤ k)
    (hp : ¬ e.Prime) (he : k + 2 ≤ e) (he' : e ≤ outerPrimeLimit k) (hu : IsUnit u)
    (hd : ∀ i : ℕ, 0 < i → i ≤ k + 1 → i ∣ n)
    (hl : 1 ≤ l) (hl' : l < e) (hb : (n : ZMod e) = l • u) :
    3 ≤ l ∧ (l ≤ k ∨ l + 4 ≤ e) := by
  have hupper : e ≤ 2 * k + 1 := by
    unfold outerPrimeLimit at he'
    split at he' <;> omega
  obtain ⟨p, ⟨q, heq⟩, hp₂, hpe⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  have hq₂ : 2 ≤ q := by
    by_contra! h
    rcases show q = 0 ∨ q = 1 by omega with rfl | rfl <;> simp at heq <;> omega
  let d := max p q
  have hde : d ∣ e := by
    rcases le_total p q with h | h
    · rw [show d = q from max_eq_right h, heq]
      exact dvd_mul_left _ _
    · rw [show d = p from max_eq_left h, heq]
      exact dvd_mul_right _ _
  have hdp : p ≤ d := le_max_left _ _
  have hdq : q ≤ d := le_max_right _ _
  have he₂ : 2 * d ≤ e := by
    rcases le_total p q with h | h
    · rw [show d = q from max_eq_right h, heq]
      exact Nat.mul_le_mul_right _ hp₂
    · rw [show d = p from max_eq_left h, heq, Nat.mul_comm p q]
      exact Nat.mul_le_mul_right _ hq₂
  have hsq : e ≤ d * d := heq.trans_le (Nat.mul_le_mul hdp hdq)
  have hd₃ : 3 ≤ d := by nlinarith
  have hdn := hd d (by omega) (by omega)
  let f := ZMod.castHom hde (ZMod d)
  have hdl : d ∣ l := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    apply (hu.map f).mul_right_cancel
    have h := congrArg f hb
    rw [map_natCast, map_nsmul, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff n d).mpr hdn] at h
    rw [zero_mul, ← h]
  have h₁ := Nat.le_of_dvd hl hdl
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt hl') (Nat.dvd_sub hde hdl)
  refine ⟨by omega, ?_⟩
  rcases lt_or_ge d 4 with hd4 | hd4
  · have : d = 3 := by omega
    rw [this] at hsq
    omega
  · omega

/-- If the second class could contribute a positive ramp, its
coefficient would be at least four below the order. The resulting
two-label estimate lies strictly below the baseline at the join. -/
private theorem outer_two_power_gap {k e l : ℕ} (he : k + 2 ≤ e) (hl : 1 ≤ l)
    (hgap : l + 4 ≤ e) (s : ℝ) : 2 * s - 1 / (l : ℝ) < e * bandBase k s := by
  have hb := sub_mul_bandBase_le_topHoleBudget (k := k) (by omega : 2 ≤ e) s
  norm_num [topHoleBudget] at hb
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hgap' : (l : ℝ) + 4 ≤ e := by exact_mod_cast hgap
  have hbudget : (2 * ((k : ℝ) + 3) - e) / (((k : ℝ) + 1) * (k + 2)) < 1 / l := by
    rw [div_lt_div_iff₀ (by positivity) hl']
    nlinarith [sq_nonneg ((k : ℝ) + 1 - l),
      mul_nonneg (sub_nonneg.mpr hgap') hl'.le, Nat.cast_nonneg (α := ℝ) k]
  linarith

/-- A competitive two-label row at a composite order can only attain
the multiples rate, with the target below the start of the ramp. -/
theorem outer_two_power {k e l : ℕ} {u : ZMod e} (D : OuterProfileData U S P a s k)
    (hp : ¬ e.Prime) (he : k + 2 ≤ e) (he' : e ≤ outerPrimeLimit k) (hu : IsUnit u)
    (hrow : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧ ¬ e ∣ n ∧
      rowResidues (S n) e ⌊s * n⌋₊ = {0, u})
    (hl : 1 ≤ l) (hl' : l < e) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = l • u) :
    3 ≤ l ∧ (P s ≤ (s + max 0 (s - 1 / l)) / e → l * s < 1 ∧ s / e ≤ P s) := by
  obtain ⟨n, hd, hbn⟩ := (D.hd.and hb).exists
  obtain ⟨hl₃, hgap⟩ := outer_two_factor D.hk hp he he' hu hd hl hl' hbn
  refine ⟨hl₃, fun hcount => ?_⟩
  have hk := D.hk
  have hlR : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have hs : s < 1 / (l : ℝ) := by
    rcases hgap with h | h
    · exact D.hu.trans_le (one_div_le_one_div_of_le hlR (Nat.cast_le.mpr h))
    by_contra! hbad
    rw [max_eq_right (sub_nonneg.mpr hbad), le_div_iff₀ heR] at hcount
    linarith only [hcount, outer_two_power_gap he hl h s,
      mul_le_mul_of_nonneg_left D.hm heR.le]
  refine ⟨by rw [mul_comm]; exact (lt_div_iff₀ hlR).mp hs, ?_⟩
  rw [max_eq_left (sub_nonpos.mpr hs.le), add_zero, le_div_iff₀ heR] at hcount
  have he₃ : e ≤ k + 3 := by
    have hm : 0 < P s := (sub_pos.mpr D.hl).trans_le ((le_max_right _ _).trans D.hm)
    have hs' := (le_mul_bandBase k s).trans
      (mul_le_mul_of_nonneg_left D.hm (show 0 ≤ (k : ℝ) + 3 by positivity))
    have h : (e : ℝ) ≤ k + 3 := (mul_le_mul_iff_left₀ hm).mp (by linarith)
    exact_mod_cast h
  exact D.hmul e he he₃ (hrow.mono fun _ h => h.2.1)

end Erdos361.Reciprocal
