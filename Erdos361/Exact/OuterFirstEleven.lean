module

public import Erdos361.Exact.OuterProfileData
import Erdos361.Exact.OuterFirstElevenPositive
import Erdos361.Exact.OuterFirstElevenZero
import Mathlib.Tactic.NormNum

/-! # The prime-eleven profile between one tenth and one ninth -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- When eleven is the first nondivisor, its prime row forces the
minimum scale to vanish and determines the competitive profile. -/
theorem outer_first_eleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : OuterProfileData U S P a s 9)
    (h11 : ∀ᶠ n : ℕ in U, ¬ 11 ∣ n) : OuterProfileShape U S P s 9 := by
  have hm : (2 * s - 1 / 10) / 11 ≤ P s := by
    have h := D.hprime 11 (by decide) (by decide) (by decide) h11
    norm_num at h ⊢
    exact h
  rcases D.ha.eq_or_lt with ha | ha
  · exact outer_first_eleven_zero D h11 hm ha.symm
  · exact (outer_first_eleven_positive D hm ha).elim

end Erdos361.Reciprocal
