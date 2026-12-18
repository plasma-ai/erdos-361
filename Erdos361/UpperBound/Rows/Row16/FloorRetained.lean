module

public import Erdos361.UpperBound.Rows.Row16.FloorRetainedConductor
import Erdos361.UpperBound.Rows.Row16.FloorRetainedOrders
import Erdos361.UpperBound.Rows.Row16.FloorRetainedSeven
import Mathlib.Tactic.NormNum

/-! # The late retained-prefix bound shared by the floor and interleaved trims -/

@[expose] public section

open Filter

namespace Erdos361.Row16

/-- Profile excess on the late cutoff band bounds every retained prefix up to
one fifth by the maximum of the rational and site allowances. -/
theorem floor_retained_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s A : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60) (hA₀ : 0 ≤ A) (hA₁ : A ≤ 1 / 5)
    (hex : (2 * s - 1 / 6) / 7 < P s) : P A ≤ max (g15PrefixCap A) (A / 16) := by
  by_contra! h
  obtain ⟨d, hd, htail⟩ := floor_retained_conductor hP h60 hA₀ hA₁ h
  by_cases h7 : d = 7
  · subst d
    have htail7 : LabelTail U S 7 0 (4 / 35) := by simpa [floorRetainedHeight] using htail
    exact hex.not_ge (floor_retained_seven hP hs₀ hs₁ htail7)
  have hd' : d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 13 ∨ d = 14 := hd.resolve_left h7
  rw [floorRetainedHeight, ite_eq_right h7] at htail
  rcases floor_retained_order_cap hP h60 hs₀ hs₁ hd' htail with h | ⟨_, htail7⟩
  · exact hex.not_ge h
  · exact hex.not_ge (floor_retained_seven hP hs₀ hs₁ htail7)

end Erdos361.Row16
