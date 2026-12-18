module

public import Erdos361.Exact.TwoBandLeftPeriod
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Rows.T3.Hull
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The gap around one tenth at the left endpoint

Below one tenth, double a member. Above it, add the least positive
member. Each operation would produce a forbidden period. The two
gaps leave too little mass by the elevenfold sum bound.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Excluding the open interval suffices even at both of its endpoints. -/
private theorem two_band_left_flat {l u : ℝ} (hP : StandingProfile U S P a)
    (hl : 0 ≤ l) (hlu : l ≤ u)
    (hno : ∀ {z : ℕ → ℕ} {t : ℝ}, IsActualPeriod U S z t → l < t → t < u → False) :
    P u = P l := by
  have hgap := (exclusion U S P l u hP.toIsProfile hP.omits (by
    intro z t hlt htu hz ht
    exact False.elim (hno ⟨hz, ht, hl.trans_lt hlt⟩ hlt htu))).1
  apply T3.profile_eq_of_gap hP hl hlu
  intro x y hx hy
  filter_upwards [hgap x y hx hy] with n hn
  exact fun z hz h₁ h₂ => hn z hz ⟨h₁, h₂⟩

/-- At equality the two adjacent open gaps leave at most a single
exceptional scale, which contributes no mass. -/
theorem two_band_left_gap (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (hm : P (79 / 280) = 1 / 20)
    (ha : 22 / 245 ≤ a) (hu : a < 1 / 10) : False := by
  have hx : ∀ᶠ n in U, leastPositive (S n) ∈ S n :=
    Eventually.of_forall fun n => Row1.leastPositive_mem (S n)
  set g := 4 * (79 / 280 - a - 1 / 20) / 3 with hg
  have hperiod {z : ℕ → ℕ} {t : ℝ} (hz : IsActualPeriod U S z t)
      (hl : 9 / 70 ≤ t) (ht : t < 1 / 5) :=
    two_band_period hP hS hm (by linarith) hz hl ht
  obtain ⟨hmass, hbound⟩ := hperiod (Row1.isActualPeriod_two_mul hx hP.scale (by linarith))
    (by linarith) (by linarith)
  have hl : P (1 / 10) = P (g / 2) := by
    apply two_band_left_flat hP (by linarith) (by linarith)
    intro z t hz h₁ h₂
    have h := hperiod (Row1.isActualPeriod_two_mul hz.mem hz.tendsto hz.pos)
      (by linarith) (by linarith)
    linarith [h.2]
  have hr : P (1 / 5 - a) = P (1 / 10) := by
    apply two_band_left_flat hP (by norm_num) (by linarith)
    intro z t hz h₁ h₂
    have h := hperiod (Row1.isActualPeriod_add hx hz.mem hP.scale hz.tendsto (by linarith))
      (by linarith) (by linarith)
    linarith [h.2]
  have htop := profile_monotone hP.toIsProfile (show 79 / 280 - 2 * a ≤ 1 / 5 - a by linarith)
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have h := T3.hull_le hP hx hP.scale 11 0 (by decide) (show a ≤ g / 2 by linarith) (by norm_num)
  norm_num at h
  rcases max_choice (1 / 11 - a) (g / 2 - 1 / 11) with hmax | hmax <;> linarith

end Erdos361.Reciprocal
