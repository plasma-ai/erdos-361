module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinCeilings
import Erdos361.Exact.EighthJoinLarge
import Erdos361.Exact.EighthJoinMid
import Erdos361.Exact.EighthJoinPair
import Erdos361.Exact.EighthJoinSmall
import Erdos361.Exact.EighthJoinTiny

/-! # The four extremal shapes at 23/60 -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- After removing the modular alternative, small positive minima
are impossible. The remaining scales force one of the three bands. -/
theorem eighth_join_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) : EighthJoinShape U S P := by
  rcases eighth_join_ceilings D with h | hf
  · exact Or.inr (Or.inr h)
  rcases lt_or_ge a (1 / 24) with ha | ha
  · exact (eighth_join_tiny D ha hf).elim
  have hc : LongThirdCap U S P := eighth_join_pair D ha hf
  rcases lt_or_ge a (1 / 9) with hl | hl
  · exact (eighth_join_small D ha hl hc).elim
  rcases le_or_gt a (18 / 145) with hu | hu
  · exact Or.inl (Or.inr (eighth_join_mid D hl hu hc))
  rcases eighth_join_large D hu hc with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)

end Erdos361.Reciprocal
