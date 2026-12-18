module

public import Erdos361.Exact.FourthProfileDefs
import Erdos361.Exact.FourthProfileLarge
import Erdos361.Exact.FourthProfileSmall
import Erdos361.Exact.FourthProfileTrim
import Erdos361.Exact.FourthProfileEleven
import Erdos361.Exact.FourthProfileThirteen
import Erdos361.Exact.FourthProfileZero
import Mathlib.Tactic.NormNum

/-! # The profile classification on the fourth band for multiples of 420 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Between one fifth and one quarter, every competitive profile has
one of the six shapes specified by the finite counts. -/
theorem fourth_profile {s : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4) : FourthProfile s := by
  intro U S P a p l b hP hS ha hc hm
  rcases le_or_gt (1 / 10) a with h | h
  · exact fourth_large_case hP hc hl hu (fourth_profile_trim hP hS h) hm
  have hx := hS.mono fun _ hn => hn.2
  rcases hc with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, h13⟩ | ⟨rfl, rfl, rfl, h9⟩
  · refine fourth_prime_case hP hx ha hl hu (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ hm
    intro t ht₁ ht₂
    simpa only [Nat.cast_ofNat, show (11 : ℝ) - 1 = 10 by norm_num] using
      fourth_profile_eleven hP hS ha h ht₁ ht₂
  · have hclass := (h13.mono fun _ hn => hn.1).and hx
    refine fourth_prime_case hP hx ha hl hu (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ hm
    intro t ht₁ ht₂
    simpa only [Nat.cast_ofNat, show (13 : ℝ) - 1 = 12 by norm_num] using
      fourth_profile_thirteen hP hclass (h13.mono fun _ hn => hn.2) ha h ht₁ ht₂
  · refine fourth_nine_case hP hx ha hl hu ?_ hm
    intro hjoin
    obtain ⟨he, _, hfull⟩ := fourth_profile_zero hP (h9.and hx) ha h hjoin
    exact ⟨he, hfull⟩

end Erdos361.Reciprocal
