module

public import Erdos361.Exact.FifthProfileData
import Erdos361.Exact.FifthProfileGcd
import Erdos361.Exact.FifthProfileJoin
import Erdos361.Exact.FifthProfileLarge
import Erdos361.Exact.FifthProfilePrime
import Erdos361.Exact.FifthProfileResidual
import Erdos361.Exact.FifthProfileTops
import Erdos361.Exact.FifthProfileTopsShifted
import Erdos361.Exact.FifthProfileTwo

/-! # Classification on the open fifth band -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A competitive prefix on multiples of 420 has one of the two
interval shapes, one of the three progression shapes or the order-nine
shape at the join. -/
theorem fifth_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : FifthProfileData U S P a s) :
    FifthProfileShape U S P s := by
  rcases le_or_gt a (5 / 42) with ha | ha
  case inr => exact fifth_profile_large D ha
  rcases fifth_profile_gcd D with h | ⟨-, hg⟩
  · exact h
  have hjoin := hg ha
  rcases fifth_profile_join D with ⟨hhalf, d, hd, hd52, hrow⟩ | hlarge |
      ⟨p, hp, r, hfib⟩ | ⟨d, e, r, hshift, hd28⟩
  · exact fifth_profile_two D (fifth_profile_tops D hjoin ha hhalf hd hd52 hrow)
  · exact (fifth_profile_residual D ha hlarge).elim
  · exact fifth_profile_prime D hp hfib
  · exact fifth_profile_two D (fifth_profile_tops_shifted D hjoin ha hshift hd28)

end Erdos361.Reciprocal
