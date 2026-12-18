module

public import Erdos361.UpperBound.Rows.Row10.SmallMin
import Erdos361.Exact.HalfTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding small minimum scales near one half -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A top term congruent to the omitted target leaves a multiple of the
modulus at least half as large as the target. A conductor below one half
would supply this multiple. -/
private theorem no_half_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {d : ℕ} {c C : ℝ} (homit : ∀ᶠ n in U, n ∉ S n)
    (hch : c ≤ 1 / 2) (hC : C < 1 / 2)
    (hy : ∀ᶠ n in (U : Filter ℕ), ∃ y : ℕ, y ∈ S n ∧ (17 / 36 : ℝ) * n < y ∧
      (y : ℝ) ≤ c * n ∧ (y : ZMod d) = n) :
    ¬ Row10.HasConductor U S d C := by
  intro h
  obtain ⟨n, hn, hfill, y, hyS, _, hyc, hym⟩ := (homit.and ((h _ hC).and hy)).exists
  have hhalf := hyc.trans (mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg n))
  have hyn : y ≤ n := by
    exact_mod_cast (show (y : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hdiv : d ∣ n - y := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hyn, hym, sub_self]
  have hdiff := hfill (n - y) hdiv (by rw [Nat.cast_sub hyn]; linarith)
  exact hn (by simpa only [Nat.add_sub_of_le hyn] using (S n).add_mem hyS hdiff)

/-- Full density on the upper interval rules out all three conductors
in the small-minimum estimate at 17/36. Its strict saving then forces
the least positive member to have scale greater than 1/100. -/
theorem half_small_scale {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 17 / 36 < c) (hch : c ≤ 1 / 2)
    (htail : P c - P (17 / 36) = c - 17 / 36) (hm : c - 1 / 3 ≤ P c) :
    1 / 100 < a := by
  by_contra! ha
  have hno (d : ℕ) (hd : 0 < d) (C : ℝ) (hC : C < 1 / 2) :
      ¬ Row10.HasConductor U S d C :=
    no_half_conductor hP.omits hch hC (half_tail hP hc htail d hd)
  have hsave := Row10.smallMin_profile_saving hP hS
    (show (9 / 22 : ℝ) ≤ 17 / 36 by norm_num) le_rfl ha
    (hno _ (by decide) _ (by norm_num)) (hno _ (by decide) _ (by norm_num))
    (hno _ (by decide) _ (by norm_num))
  linarith

/-- In particular a vanishing minimum scale is impossible. -/
theorem half_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 17 / 36 < c) (hch : c ≤ 1 / 2)
    (htail : P c - P (17 / 36) = c - 17 / 36) (hm : c - 1 / 3 ≤ P c)
    (ha : a = 0) : False := by
  linarith [half_small_scale hP hS hc hch htail hm]

end Erdos361.Reciprocal
