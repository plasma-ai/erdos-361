module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.Donor
import all Erdos361.UpperBound.Rows.Row16.LargeCorridorDonors
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The last triangle of the order-seven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The prefix reaches beyond three tenths, so step and parameter
cannot both be one. Step two gives a fourfold interval containing
the target. Parameter two leaves the last triangle by fivefold sums. -/
theorem seven_late_triangle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 256 / 825 ≤ s) (hu : s < 19 / 60) (hm : P s = (2 * s - 1 / 6) / 7)
    (ha : 2 * ((2 * s - 1 / 6) / 7) ≤ a) (hb : a < 1 / 7) :
    5 / 16 ≤ s ∧ (6 - 16 * s) / 7 ≤ a := by
  have hp : 0 < P s := by linarith
  obtain ⟨D, hw⟩ := A10.exists_prefixDonor_with_span hP (by linarith) hp
  have htop : 3 / 10 < D.b := by
    by_contra! h
    have hcap := (Row16.scaled_all (s := 3 / 10) (by norm_num) (by norm_num)).profile_le
      hP hS (by linarith) (by linarith)
    linarith [D.mass_eq, Shared.profile_monotone hP.toIsProfile h]
  have hspan := D.span
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ D.d * (D.k : ℝ) := by exact_mod_cast h
    linarith [D.b_le, mul_le_mul_of_nonneg_right hprod hp.le]
  have hdiv (h : D.d ∣ 60) : ∀ᶠ n in U, D.d ∣ n := hS.mono fun _ hn => h.trans hn.1
  rcases Row16.small_donor_type D.d_pos D.k_pos hdk with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · exfalso
    apply D.no_straddle_of_dvd hP (h := 4) (by simp [hk]) (by simp [hd]) (hdiv (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    constructor <;> linarith [D.b_le]
  · norm_num [hd, hk] at hw
    linarith
  · have hleft : (6 - 16 * s) / 7 ≤ a := by
      by_contra! h
      apply D.no_straddle_of_dvd hP (h := 5) (by simp [hk]) (by simp [hd]) (hdiv (by simp [hd]))
      norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
      constructor <;> linarith [D.b_le]
    exact ⟨by linarith, hleft⟩

end Erdos361.Reciprocal
