module

public import Erdos361.Exact.ThirdJoinTransfer
import Erdos361.Exact.ThirdJoinCorridor
import Erdos361.Exact.ThirdJoinLarge
import Erdos361.Exact.ThirdJoinPair
import Erdos361.Exact.SevenLateSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two extremal profiles at nineteen sixtieths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Filter

/-- Below twice the order-seven bound, equality forces the zero
class to be full even at the transition. -/
theorem seven_late_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 ≤ a)
    (hl : 256 / 825 ≤ s) (hu : s ≤ 19 / 60) (hm : P s = (2 * s - 1 / 6) / 7)
    (hb : a < 2 * ((2 * s - 1 / 6) / 7)) :
    ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam ∧ μ 0 = s := by
  by_contra hmiss
  have h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 < s := by
    intro μ lam hL
    have hzero := labelMass_le_width (by decide : 0 < 7) hP (by linarith) hL 0
    exact lt_of_le_of_ne (hzero.trans (max_le (by linarith) (by linarith)))
      (fun heq => hmiss ⟨μ, lam, hL, heq⟩)
  have D : SevenLateData U S P a s := ⟨hP, hS, ha, by linarith, hl, hu, hm, h7⟩
  exact seven_late_small D (seven_late_cap D) hb

/-- A competitive prefix fills the interval above one quarter
or the zero residue class modulo seven. -/
theorem third_join_profile : ThirdJoinProfile := by
  intro U S P a hP hS ha hm
  rcases le_or_gt (1 / 7) a with h | h
  · exact Or.inl (third_join_large hP hS hm h)
  rcases le_or_gt (2 / 15) a with hb | hb
  · exact (third_join_corridor hP hS hm hb h).elim
  exact Or.inr (seven_late_labels hP hS ha (by norm_num) le_rfl (by linarith) (by linarith))

end Erdos361.Reciprocal
