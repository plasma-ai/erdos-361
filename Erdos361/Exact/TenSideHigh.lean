module

public import Erdos361.Exact.TenSideHighData
import Erdos361.Exact.TenSideHighPair
import Erdos361.Exact.TenSideHighLarge
import Erdos361.Exact.TenSideHighScores
import Erdos361.Exact.TenSideHighFour
import Erdos361.Exact.TenSideHighResidue
import Erdos361.Exact.TenSideHighThree
import Erdos361.Exact.TenSideHighTwo

/-! # High positive minima at the order-ten cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At equality, a high minimum forces either a full interval between
one eleventh and one tenth or an empty prefix below one quarter. -/
theorem ten_side_high_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 327 / 5000 ≤ a) (hm : P (67 / 220) = 3 / 55) :
    P (1 / 10) - P (1 / 11) = 1 / 110 ∨ P (1 / 4) = 0 := by
  have D : TenSideHighData U S P a := ⟨hP, hS, ha, hm, ten_side_high_pair hP hS ha hm⟩
  rcases lt_or_ge a (153 / 1100) with hu | hu
  · rcases ten_side_high_scores D hu with ⟨hb, hp⟩ | ⟨hl, hb, hp⟩ | ⟨hl, hp⟩
    · obtain ⟨d, h, hc, ⟨R⟩⟩ := ten_side_high_four D hb hp
      exact (ten_side_high_residue D R hc).elim
    · exact Or.inl (ten_side_high_three D hl hb hp)
    · exact (ten_side_high_two D hl hu hp).elim
  · exact Or.inr (ten_side_high_large D hu)

end Erdos361.Reciprocal
