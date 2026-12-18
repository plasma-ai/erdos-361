module

public import Erdos361.UpperBound.Rows.Row4.Assembly
public import Erdos361.UpperBound.Rows.Row4.CapAssembly
public import Erdos361.UpperBound.Rows.Row4.LargeTripleUnsaturated
import Erdos361.UpperBound.Rows.Row4.Donor
import Erdos361.UpperBound.Rows.Row4.LargeWindows
import Erdos361.UpperBound.Rows.Row4.RankCaps
import Erdos361.UpperBound.Rows.Row4.Tiny
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.NormNum

/-! # The complete Row 4 scale cover -/

@[expose] public section

namespace Erdos361.Row4

/-- Four intervals from the large window and donor proofs reach anchor A3. -/
theorem large : ScaledPrefixBound 4620 (23 / 60) (1 / 12) (1 / 10) (29 / 215) := by
  apply ScaledPrefixBound.of_cover
  intro a ha hs
  rcases le_or_gt a (1 / 9) with h₁ | h₁
  · exact ⟨1 / 10, 1 / 9, ha, h₁, largeWindows.restrict (by norm_num)⟩
  rcases le_or_gt a (23 / 180) with h₂ | h₂
  · exact ⟨1 / 9, 23 / 180, h₁.le, h₂, largeTriple⟩
  rcases le_or_gt a (2 / 15) with h₃ | h₃
  · exact ⟨23 / 180, 2 / 15, h₂.le, h₃, largeTwoWindows.restrict (by norm_num)⟩
  · exact ⟨2 / 15, 29 / 215, h₃.le, hs, largeDonor⟩

/-- The unconditional scaled bound at the cutoff of Row 4. -/
theorem scaledPrefixBound : ScaledPrefixBound 4620 (23 / 60) (1 / 12) 0 (23 / 60) :=
  scaledPrefixBound_of_ranges (tiny_of_rankCap tinyRankCap) (small_of_ranks rankCaps) large

/-- Row 4 of the middle cover. -/
theorem holds : (⟨4620, 23 / 60, 23 / 60, 0, 1 / 12⟩ : MiddleRow).Holds :=
  holds_of_ranges (tiny_of_rankCap tinyRankCap) (small_of_ranks rankCaps) large

end Erdos361.Row4
