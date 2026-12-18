module

public import Erdos361.Exact.OuterStableData
import Erdos361.Exact.OuterProfileGcd
import Erdos361.Exact.OuterLarge
import Erdos361.Exact.OuterFirstEleven
import Erdos361.Exact.OuterSparse
import Erdos361.Exact.OuterTwo
import Erdos361.Exact.OuterLow

/-! # Classification of competitive monoid prefixes below one sixth -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- After the gcd and large minimum cases, a competitive prefix
occupies two residue classes. The first prime-eleven ramp admits
a direct classification when eleven does not divide the target. -/
theorem outer_classification (k : ℕ) (s : ℝ) : OuterClassification k s := by
  intro U S P a D
  rcases outer_profile_gcd D with h | hg
  · exact h
  by_cases ha : OuterLargeScale k a s
  · exact outer_large D hg ha
  rcases le_or_gt k 9 with hk | hk
  · by_cases h9 : k = 9 → ∀ᶠ n : ℕ in U, 11 ∣ n
    · exact outer_two D hg (outer_low D hg hk ha h9)
    obtain ⟨rfl, h11⟩ := Classical.not_imp.mp h9
    exact outer_first_eleven D (Ultrafilter.eventually_not.mpr h11)
  exact outer_two D hg (outer_sparse D hg hk ha)

end Erdos361.Reciprocal
