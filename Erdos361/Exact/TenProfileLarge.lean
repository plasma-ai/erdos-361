module

public import Erdos361.Exact.TenProfileDefs
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Excluding large minima at the three-band cutoff

At scales at least one fifth the reflection about the omitted half-target
bounds the full mass. At smaller scales the projected word with three
identical cutoffs forces a short prefix. Its reflection about the target
less four minima would leave too many holes in the terminal interval.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem ten_half_reflect (hP : StandingProfile U S P a)
    (h2 : ∀ᶠ n in U, 2 ∣ n) (ha : 1 / 5 ≤ a) : P (3 / 10) ≤ 1 / 20 := by
  have homit : ∀ᶠ n in (U : Filter ℕ), ¬ MemInt (S n) ((n / 2 : ℕ) : ℤ) := by
    filter_upwards [hP.omits, h2] with n hn hd
    rintro ⟨m, hm, heq⟩
    have he : m = n / 2 := by exact_mod_cast heq
    exact (reflection (S n) n hn).2 2 hd (he ▸ hm)
  have hμ : Tendsto (fun n : ℕ => (((n / 2 : ℕ) : ℤ) : ℝ) / n) U (𝓝 (2 * (1 / 4))) := by
    simp only [Int.cast_natCast]
    refine tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop ?_
    filter_upwards [h2] with n hn
    have he : 2 * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hn
    rw [abs_le]
    constructor <;> linarith
  have hpair := pairCountOmittedLimit hP.toIsProfile homit hμ (α := 1 / 5) (β := 3 / 10)
    (by norm_num) (by norm_num)
  norm_num at hpair
  linarith [profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ ha]

/-- A competitive profile at three tenths has scale strictly below 7/50. -/
theorem ten_profile_large (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (3 / 10) = 3 / 55) (hproj : TenProjection P a) : a < 7 / 50 := by
  by_contra! ha
  have ha' : a < 1 / 5 := by
    by_contra! h
    have h2 := hS.mono fun _ hn => (by decide : 2 ∣ 420).trans hn.1
    linarith [ten_half_reflect hP h2 h]
  let t := (1 + a - 3 / 10) / 3
  have ht : 0 ≤ t := by unfold t; linarith
  have ht' : t ≤ 3 / 10 := by unfold t; linarith
  have ht'' : t - a ≤ a := by unfold t; linarith
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  have hword := hproj [t, t, t] (by simp [ht, ht']) (by simp; unfold t; linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hzero _ ht''] at hword
  have hsize := profile_sub_le hP.toIsProfile ht'
  have hp : 1 / 55 ≤ P (3 / 10 - a) := by unfold t at *; linarith
  have hlt : a ≤ 3 / 10 - a := by
    by_contra! h
    linarith [hzero _ h.le]
  have hbound := profile_sub_le hP.toIsProfile hlt
  rw [hzero _ le_rfl] at hbound
  -- The pair count on (t, 3/10] and its reflection in n - 4x.
  obtain ⟨homit, hlim⟩ := omittedPeriodMultiple hP (leastPositive_actualPeriod hP
    (by linarith)) 4
  have href : P (3 / 10) - P t + (P (1 - 4 * a - t) - P (1 - 4 * a - 3 / 10)) ≤
      3 / 10 - t := by
    have heq : 1 - 4 * a = 2 * ((1 - 4 * a) / 2) := by ring
    rw [heq]
    apply pairCountOmittedLimit hP.toIsProfile homit _ ht ht'
    rw [← heq]
    simpa only [Int.cast_sub, Int.cast_mul, Nat.cast_ofNat] using hlim
  rw [hzero _ (by linarith : 1 - 4 * a - 3 / 10 ≤ a)] at href
  have hshift := profile_sub_le hP.toIsProfile
    (show 1 - 4 * a - t ≤ 3 / 10 - a by unfold t; linarith)
  unfold t at *
  linarith

end Erdos361.Reciprocal
