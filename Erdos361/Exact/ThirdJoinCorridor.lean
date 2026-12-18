module

public import Erdos361.UpperBound.Shared.Basic
import all Erdos361.UpperBound.Rows.Row16.LargeCorridorDonors
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row20.Exterior
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum scales between two fifteenths and one seventh

The pure triple leaves enough mass below the final window to use
a translated Lev interval. Six and seven summands restrict its
endpoints. Reflection then forces an interior member whose complement
lies in the threefold, fourfold or fivefold interval.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Reflection about one sixth and about half the target less
three minimum terms leaves positive mass between the two ranges. -/
private theorem third_join_gap (hP : StandingProfile U S P a)
    (hm : 11 / 168 ≤ P (19 / 60)) (ha : 2 / 15 ≤ a) (hb : a < 1 / 7) :
    P (1 / 5) < P (11 / 40) := by
  have hleft := Row20.centered_le_radius hP (by linarith)
    (h := 6) (ρ := 1 / 30) (by decide) (by norm_num) (by norm_num; exact ha)
    (by norm_num; linarith)
  norm_num at hleft
  rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ha, add_zero] at hleft
  have hr := reflectedShell_minimum hP (by linarith) 3
    (t := 11 / 40) (s := 19 / 60) (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at hr
  have hright : P (19 / 60) - P (11 / 40) ≤ 13 / 420 :=
    hr.trans (max_le (by linarith) (by linarith))
  linarith

/-- The shorter prefix cannot accommodate an interior member
and still omit the target. -/
theorem third_join_corridor_bound (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 11 / 168 ≤ P (19 / 60)) (ha : 2 / 15 ≤ a) (hb : a < 1 / 7) : False := by
  have h60 := hS.mono fun _ hn => hn.1
  have hx := leastPositive_actualPeriod hP (by linarith)
  have hW := T3.pureTriple (d := 60) (by decide) U S P a _ a (19 / 60) hP h60 hx
    (by linarith) (by linarith) (by linarith)
  unfold windowMass at hW
  have hp : 0 < P (19 / 60 - a) := by linarith
  obtain ⟨D⟩ := A10.exists_prefixDonor hP (by linarith) hp
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ (D.d : ℝ) * D.k := by
      exact_mod_cast (show 3 ≤ D.d * D.k by omega)
    linarith [mul_le_mul_of_nonneg_right hprod hp.le, D.span, D.b_le]
  have hdvd (j : ℕ) (hj : j ∣ 60) : ∀ᶠ n in U, j ∣ n := h60.mono fun _ hn => hj.trans hn
  have hspan := D.span
  have htop := D.b_le
  rcases Row16.small_donor_type D.d_pos D.k_pos hdk with
    ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · apply D.no_straddle_of_dvd hP (h := 6) (by simp [hk]) (by simp [hd])
      (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hspan ⊢
    constructor <;> linarith
  · have h₆ := D.no_straddle_of_dvd hP (h := 6) (by simp [hk]) (by simp [hd])
      (hdvd _ (by simp [hd]))
    have h₇ := D.no_straddle_of_dvd hP (h := 7) (by simp [hk]) (by simp [hd])
      (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hspan h₆ h₇
    specialize h₆ (by linarith)
    have hl₇ : 1 ≤ 7 * a + 2 * (D.b - a) - 2 * P (19 / 60 - a) := by
      by_contra! h
      linarith [h₇ h]
    obtain ⟨z, ζ, hl, hu, hz, hlim⟩ := T3.exists_member_of_lt hP (by norm_num)
      (by norm_num) (third_join_gap hP hm ha hb)
    suffices hit : ∀ᶠ n in U, n ∈ S n by
      obtain ⟨n, hn, hn'⟩ := (hit.and hP.omits).exists
      exact hn' hn
    by_cases h : ζ < 23 / 112
    · apply Row16.complement_hit hP D hd (h := 4) (j := 2) (by norm_num [hk]) hz hlim
      all_goals norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]; linarith
    by_cases h' : ζ < 15 / 56
    · apply Row16.complement_hit hP D hd (h := 5) (j := 1) (by norm_num [hk]) hz hlim
      all_goals norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]; linarith
    apply Row16.complement_hit hP D hd (h := 3) (j := 2) (by norm_num [hk]) hz hlim
    all_goals norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]; linarith
  · apply D.no_straddle_of_dvd hP (h := 6) (by simp [hk]) (by simp [hd])
      (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hspan ⊢
    constructor <;> linarith

/-- At nineteen sixtieths the ramp exceeds the corridor bound. -/
theorem third_join_corridor (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (19 / 60) = 1 / 15) (ha : 2 / 15 ≤ a) (hb : a < 1 / 7) : False :=
  third_join_corridor_bound hP hS (by linarith) ha hb

end Erdos361.Reciprocal
