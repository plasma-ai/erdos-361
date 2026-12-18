module

public import Erdos361.Exact.ElevenSideData
import all Erdos361.Exact.ElevenExtendProfile
import Erdos361.Exact.ElevenProfile
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.TypedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The three-tenths anchor and the large minima

At positive minimum, equality at three tenths would fill the first
band. Its sevenfold sum reflects across the target and leaves no
room for the required increase. At large minima only the upper
transition can reach the order-eleven bound.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem eleven_side_anchor (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 3 / 10 < s) (hu : s ≤ 43 / 140) (hm : P s = (4 * s - 3 / 5) / 11)
    (ha : 0 < a) : P (3 / 10) < 3 / 55 := by
  by_contra! h
  obtain ⟨heq, hf | hf⟩ := eleven_profile hP hS h
  · have hr := reflectRow hP.toIsProfile hP.omits (leastPositive_actualPeriod hP ha)
      (by decide : 1 ≤ 7) 0 (bot := 1 / 11) (top := 1 / 10) (b := 3 / 10) (t := 43 / 140)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hr
    linarith [Shared.profile_monotone hP.toIsProfile hu]
  · obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U (by norm_num : (0 : ℝ) ≤ 3 / 10) 11
    have hzero : μ 0 = 3 / 10 := tendsto_nhds_unique (hL.mass 0) hf
    have hle := labelMass_le_width (by decide) hP (by norm_num) hL 0
    exact (hle.trans_lt (max_lt (by linarith) (by linarith))).ne hzero

theorem eleven_side_high (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 3 / 10 < s) (hu : s ≤ 43 / 140) (hm : P s = (4 * s - 3 / 5) / 11)
    (ha : 327 / 5000 ≤ a) : s = 43 / 140 ∧ P (1 / 4) = 0 := by
  have hbound := T5b.high (D := 420) (aHi := a) (s := s) (v := max (3 / 55) (s - 1 / 4))
    dvd_rfl (le_max_left _ _) (le_max_right _ _)
  have hb := hbound.profile_le hP hS ha le_rfl
  have h : s = 43 / 140 := by rcases le_max_iff.mp hb with h | h <;> linarith
  exact ⟨h, extend_high (s := s) hP hS (by linarith) (by linarith) ha⟩

end Erdos361.Reciprocal
