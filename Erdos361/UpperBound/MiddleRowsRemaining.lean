module

public import Erdos361.UpperBound.MiddleEquivalence
import Erdos361.UpperBound.Rows.Row0.CentralAssembly
import Erdos361.UpperBound.Rows.Row1.Assembly
import Erdos361.UpperBound.Rows.Row2.Assembly
import Erdos361.UpperBound.Rows.Row3.Assembly
import Erdos361.UpperBound.Rows.Row4.Reduction
import Erdos361.UpperBound.Rows.Row5.Mid
import Erdos361.UpperBound.Rows.Row6.Assembly
import Erdos361.UpperBound.Rows.Row10.Row
import Erdos361.UpperBound.Rows.Row13.Row
import Erdos361.UpperBound.Rows.Row14.Main
import Erdos361.UpperBound.Rows.Row15.Main
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Rows.Row17.Main
import Erdos361.UpperBound.Rows.Row18.Main
import Erdos361.UpperBound.Rows.Row19.Donors
import Erdos361.UpperBound.Rows.Row20.Main
import Erdos361.UpperBound.Rows.Row21.Main
import Erdos361.UpperBound.Rows.Row22.Main
import Erdos361.UpperBound.Rows.Row23.Main
import Erdos361.UpperBound.Rows.Row24.UpperPackingAssembly
import Erdos361.UpperBound.Rows.Row25.Main
import Erdos361.UpperBound.Rows.Row26.Main

/-! # Assembly of the middle law from the five direct bounds and the other 22 rows -/

@[expose] public section

namespace Erdos361

/-- The proved rows beyond the five direct bounds. -/
def provedMiddleRows : List MiddleRow := [
  ⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩,
  ⟨420, 79 / 280, 79 / 280, 0, 1 / 20⟩,
  ⟨4620, 921 / 3080, 921 / 3080, 0, 3 / 56⟩,
  ⟨60060, 67 / 220, 67 / 220, 0, 3 / 55⟩,
  ⟨4620, 23 / 60, 23 / 60, 0, 1 / 12⟩,
  ⟨4620, 59 / 140, 59 / 140, 0, 1 / 10⟩,
  ⟨4620, 37 / 84, 37 / 84, 0, 3 / 28⟩,
  ⟨6, 1 / 3, 17 / 36, 2 / 5, -1 / 20⟩,
  ⟨30, 1 / 3, 2 / 5, 1 / 4, 0⟩,
  ⟨30, 2 / 5, 11 / 24, 3 / 7, -1 / 14⟩,
  ⟨60, 1 / 5, 37 / 150, 2 / 7, -1 / 42⟩,
  ⟨60, 31 / 120, 19 / 60, 2 / 7, -1 / 42⟩,
  ⟨60, 13 / 36, 2 / 5, 3 / 7, -1 / 14⟩,
  ⟨210, 2 / 5, 4 / 9, 1 / 4, 0⟩,
  ⟨420, 2 / 9, 19 / 80, 3 / 11, -3 / 110⟩,
  ⟨420, 83 / 280, 3 / 10, 3 / 11, -3 / 110⟩,
  ⟨420, 3 / 10, 43 / 140, 4 / 11, -3 / 55⟩,
  ⟨420, 91 / 240, 27 / 70, 4 / 11, -3 / 55⟩,
  ⟨420, 21 / 50, 71 / 168, 5 / 11, -1 / 11⟩,
  ⟨420, 61 / 140, 4 / 9, 5 / 11, -1 / 11⟩,
  ⟨4620, 41 / 180, 47 / 200, 3 / 13, -1 / 52⟩,
  ⟨4620, 133 / 440, 11 / 36, 4 / 13, -1 / 26⟩]

/-- Filtering out the 22 proved rows leaves an empty list. -/
def middleRowsRemaining : List MiddleRow := middleRowsAfterFive.filter (· ∉ provedMiddleRows)

theorem middleRowsRemaining_length : middleRowsRemaining.length = 0 := by decide +kernel

theorem provedMiddleRows_holds : ∀ r ∈ provedMiddleRows, r.Holds := by
  intro r hr
  simp only [provedMiddleRows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact Row0.holds
  · exact Row1.holds
  · exact Row2.holds
  · exact row3_holds
  · exact Row4.holds
  · exact Row5.holds
  · exact Row6.holds
  · exact row10_holds
  · exact row13_holds
  · exact row14_holds
  · exact row15_holds
  · exact row16_holds
  · exact row17_holds
  · exact row18_holds
  · exact Row19.holds
  · exact Row20.holds
  · exact Row21.holds
  · exact Row22.holds
  · exact Row23.holds
  · exact Row24.holds
  · exact Row25.holds
  · exact Row26.holds

/-- The remaining rows are jointly equivalent to the middle leading term. -/
theorem middleLeadingTerm_iff_remainingRows :
    MiddleLeadingTerm ↔ ∀ r ∈ middleRowsRemaining, r.Holds := by
  rw [middleLeadingTerm_iff_rowsAfterFive]
  constructor
  · intro h r hr
    exact h r (List.mem_filter.mp hr).1
  · intro h r hr
    by_cases hp : r ∈ provedMiddleRows
    · exact provedMiddleRows_holds r hp
    · exact h r (List.mem_filter.mpr ⟨hr, by simpa using hp⟩)

/-- The direct comparisons and the assembled rows give the full middle law. -/
theorem middleLeadingTerm : MiddleLeadingTerm := by
  rw [middleLeadingTerm_iff_remainingRows]
  have h : middleRowsRemaining = [] := by decide +kernel
  simp [h]

end Erdos361
