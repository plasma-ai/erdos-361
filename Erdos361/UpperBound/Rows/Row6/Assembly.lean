module

public import Erdos361.UpperBound.Rows.Row6.Anchor
public import Erdos361.UpperBound.Rows.Row6.O2Cover
import Erdos361.UpperBound.Rows.Row6.Cover
import Erdos361.UpperBound.Rows.Row6.O1Cover
import Erdos361.UpperBound.Rows.Row6.Point
import Erdos361.UpperBound.Rows.Row6.Short
import Erdos361.UpperBound.Rows.Row6.Small

/-! # Row 6 from O2

The short, small and mid ranges with O1 give the profile bound through `4633/50000`. The
remaining low scales are the interior of O2, with the point `2/21` already bounded. -/

@[expose] public section

namespace Erdos361.Row6

/-- Row 6 on positive scales up to the lower endpoint of O2. -/
theorem profile_le_before_o2 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 0 < a)
    (ha' : a ≤ 4633 / 50000) : P (37 / 84) ≤ 3 / 28 := by
  rcases le_or_gt a (1 / 200) with h₁ | h₁
  · exact profile_le_short hP hclass ha h₁
  rcases le_or_gt a (1 / 24) with h₂ | h₂
  · exact profile_le_small hP hclass h₁.le h₂
  rcases le_or_gt a (783 / 10000) with h₃ | h₃
  · exact profile_le_mid hP hclass (Or.inl ⟨h₂.le, h₃⟩)
  rcases le_or_gt a (4 / 49) with h₄ | h₄
  · exact profile_le_o1 hP hclass h₃.le h₄
  exact profile_le_mid hP hclass (Or.inr ⟨h₄.le, ha'⟩)

/-- The Row 6 point bound follows from the O2 scales other than `2/21`. -/
theorem holds_of_o2
    (ho2 : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n : ℕ in U, 4620 ∣ n) → 4633 / 50000 < a → a < 16 / 147 →
        a ≠ 2 / 21 → P (37 / 84) ≤ 3 / 28) :
    (⟨4620, 37 / 84, 37 / 84, 0, 3 / 28⟩ : MiddleRow).Holds := by
  apply holds_of_lower
  apply scaled_of_low
  intro U S P a hP hclass ha ha'
  rcases le_or_gt a (4633 / 50000) with h | h
  · exact profile_le_before_o2 hP hclass ha h
  rcases eq_or_ne a (2 / 21) with h' | h'
  · exact profile_le_twoTwentyFirsts hP hclass h'
  exact ho2 U S P a hP hclass h ha' h'

/-- The Row 6 point bound at `37/84` on multiples of `4620`. -/
theorem holds :
    (⟨4620, 37 / 84, 37 / 84, 0, 3 / 28⟩ : MiddleRow).Holds := by
  refine holds_of_o2 fun U S P a hP hclass ha ha' _ => ?_
  rcases lt_or_ge a (2 / 21) with h | h
  · exact profile_le_o2_left hP hclass ha.le h.le
  exact profile_le_o2_right hP hclass h ha'.le

end Erdos361.Row6
