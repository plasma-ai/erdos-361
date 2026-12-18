module

public import Erdos361.Exact.SevenProfile
import Erdos361.Exact.SevenProfileSatFinite
import Erdos361.Exact.SevenProfileSatSmall
import Erdos361.Exact.SevenRangeLarge
import Erdos361.Exact.SevenLateLarge
import Erdos361.Exact.ThirdJoinProfile
import Erdos361.Exact.SevenRangeMid
import Erdos361.Exact.SevenRangeRetained
import Erdos361.Exact.SevenRangeWindows
import Erdos361.UpperBound.Rows.Row16.FloorSaturatedLarge
import Erdos361.UpperBound.Rows.Row16.Main
import all Erdos361.UpperBound.Rows.Row16.MiddleMinimum
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Stability on the order-seven interval around three tenths -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A saturated pair falls strictly below the ramp unless the zero
class modulo seven has full mass. -/
private theorem seven_range_saturated {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hl : 8 / 27 ≤ s) (hu : s ≤ 256 / 825) (ha : a ≤ 17 / 200)
    (he : 7 ≤ e) (ho : Odd e) (hen : ¬ e ∣ 60) (hb : b ≠ 0) (hc : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C) (htgt : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s + Row16.floorTrimLoss s a))
    (h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 < s) :
    P s < (2 * s - 1 / 6) / 7 := by
  by_cases hlarge : 43 ≤ e
  · exact Row16.floor_saturated_large_profile hP hd hlarge hl hu ha htgt hc hcard hmiss htail
  by_cases hfinite : 11 ≤ e
  · exact seven_saturated_finite hP hd hfinite (lt_of_not_ge hlarge) ho hen hl hu ha
      htgt hc hcard hmiss htail
  have hsmall : e = 7 ∨ e = 9 := by obtain ⟨k, hk⟩ := ho; omega
  exact seven_saturated_small hP hd hsmall hl hu ha htgt hb hc hcard hmiss htail h7

/-- The seventh power fits the budget for the entire middle range.
When `3a ≤ s`, combining the estimate `P(s - 2a) ≤ a/7` with the
width bound gives `P(s - 2a) + a/2 ≤ 9s/44`. -/
private theorem seven_range_prefix (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hl : 8 / 27 ≤ s) (hu : s ≤ 256 / 825) (ha : 17 / 200 ≤ a)
    (ha' : a < 2 * ((2 * s - 1 / 6) / 7)) :
    P (s - 2 * a) + a / 2 < (2 * s - 1 / 6) / 7 := by
  rcases le_total (s - 2 * a) a with h | h
  · rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h]
    linarith
  have hw := Shared.profile_sub_le hP.toIsProfile h
  rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ le_rfl] at hw
  rcases Row16.middle_seventh (s := s) hP (hd.and hx) (by linarith) (by linarith)
    (by linarith) with h7 | h7 | h7 <;> linarith

/-- Equality on the open ramp forces full mass in the
zero class modulo seven. -/
theorem seven_range_profile (hl : 8 / 27 ≤ s) (hu : s < 19 / 60)
    (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hm : (2 * s - 1 / 6) / 7 ≤ P s) :
    P s ≤ (2 * s - 1 / 6) / 7 ∧
      ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam ∧ μ 0 = s := by
  have has : a ≤ s := by
    by_contra! h
    linarith [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale s h.le]
  have hbound := (Row16.scaled_all (s := s) (by linarith) hu.le).profile_le
    hP (hd.and hx) ha has
  refine ⟨hbound, ?_⟩
  rcases le_total (256 / 825) s with h | hu
  · have he := le_antisymm hbound hm
    exact seven_late_labels hP (hd.and hx) ha h hu.le he (seven_late_large hP (hd.and hx) h hu he)
  have hlarge := seven_range_large hP hx hd hl hu hm
  rcases le_total (17 / 200) a with hmid | hsmall
  · exact (seven_range_mid hP hx hd hl hu hm hmid hlarge
      (seven_range_prefix hP hx hd hl hu hmid hlarge)).elim
  by_contra h
  have h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 < s := by
    intro μ lam hL
    have hzero := labelMass_le_width (by decide : 0 < 7) hP (by linarith) hL 0
    exact lt_of_le_of_ne (hzero.trans (max_le (by linarith) (by linarith)))
      (fun heq => h ⟨μ, lam, hL, heq⟩)
  obtain ⟨e, b, C, he, ho, hen, hb, hc, hcard, hmiss, htgt, htail⟩ :=
    seven_range_windows hP hx hd hl hu hm hsmall
      (fun A => seven_range_retained (A := A) hP ha hd hl hu hm h7)
  exact hm.not_gt (seven_range_saturated hP hd hl hu hsmall he ho hen hb hc hcard
    hmiss htgt htail h7)

/-- Moving cutoffs in this range have the same bound on the number
of missing multiples of seven as the cutoff at three tenths. -/
theorem seven_range_stability {M : ℕ → ℕ} (hl : 8 / 27 ≤ s) (hu : s < 19 / 60)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      M n / 7 + ((M n + n) / 7 - n / 6) ≤ A.card →
      1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100) ≤ n := by
  apply seven_stability_of_profile (by linarith) (by linarith) hlim
  intro U S P a
  exact seven_range_profile hl hu

end Erdos361.Reciprocal
