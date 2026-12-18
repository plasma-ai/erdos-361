module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minima at the order-seven ramp at 3/10

The ramp bound fixes the top of a competitive prefix. If its least
member has scale at least 3/25, the span leaves three possible
translated Lev blocks. Four or five copies then contain the target.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- On multiples of sixty a competitive profile at three tenths has
least positive scale strictly below three twenty-fifths. -/
theorem seven_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hd : ∀ᶠ n in U, 60 ∣ n) (hm : 13 / 210 ≤ P (3 / 10)) : a < 3 / 25 := by
  by_contra! ha
  obtain ⟨D, hw⟩ := A10.exists_prefixDonor_with_span hP (t := 3 / 10) (by norm_num) (by linarith)
  have hb : D.b = 3 / 10 := by
    let t := max D.b (31 / 120)
    have hbt : D.b ≤ t := le_max_left _ _
    have ht : 31 / 120 ≤ t := le_max_right _ _
    have ht' : t ≤ 19 / 60 := max_le (by linarith [D.b_le]) (by norm_num)
    have hcap := (Row16.scaled_all ht ht').profile_le hP (hd.and hx) (by linarith) (D.b_ge.trans hbt)
    have hmass := Shared.profile_monotone hP.toIsProfile hbt
    have hle : 3 / 10 ≤ t := by linarith [D.mass_eq]
    exact le_antisymm D.b_le ((le_max_iff.mp hle).resolve_right (by norm_num))
  have hspan := D.span
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ D.d * (D.k : ℝ) := by
      exact_mod_cast (show 3 ≤ D.d * D.k by omega)
    have hmul := mul_le_mul_of_nonneg_right hprod (show 0 ≤ P (3 / 10) by linarith)
    linarith
  have hcases : (D.d = 1 ∧ D.k = 1) ∨ (D.d = 2 ∧ D.k = 1) ∨ (D.d = 1 ∧ D.k = 2) := by
    have hd₂ := (Nat.le_mul_of_pos_right D.d D.k_pos).trans hdk
    have hk₂ := (Nat.le_mul_of_pos_left D.k D.d_pos).trans hdk
    have := D.d_pos
    have := D.k_pos
    by_cases h : D.d = 2
    · rw [h] at hdk
      omega
    · omega
  have hdiv (h : D.d ∣ 60) : ∀ᶠ n in U, D.d ∣ n := hd.mono fun _ hn => h.trans hn
  rcases hcases with ⟨hd', hk⟩ | ⟨hd', hk⟩ | ⟨hd', hk⟩
  · apply D.no_straddle_of_dvd hP (h := 4) (by simp [hk]) (by simp [hd']) (hdiv (by simp [hd']))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk] at hspan hw ⊢
    constructor <;> linarith
  · apply D.no_straddle_of_dvd hP (h := 4) (by simp [hk]) (by simp [hd']) (hdiv (by simp [hd']))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk] at hspan ⊢
    constructor <;> linarith
  · rcases le_total a (4 / 25) with h | h
    · apply D.no_straddle_of_dvd hP (h := 5) (by simp [hk]) (by simp [hd']) (hdiv (by simp [hd']))
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk]
      constructor <;> linarith
    · apply D.no_straddle_of_dvd hP (h := 4) (by simp [hk]) (by simp [hd']) (hdiv (by simp [hd']))
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk]
      constructor <;> linarith

end Erdos361.Reciprocal
