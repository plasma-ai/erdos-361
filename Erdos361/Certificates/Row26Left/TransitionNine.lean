module

public import Erdos361.Certificates.A15Powers.Checker

/-! # The order-13 widths in the left ninefold transition -/

@[expose] public section

namespace Erdos361.Certificates.Row26Left

open A15Powers

/-- The depth-two and depth-three tails use the full sample height. At depth four or more the
physical aperture supplies a shortened tail. -/
def transitionThirteen : Gate :=
  ⟨13, 1, 9, 13, NQ.ofFrac 623 10000, NQ.ofFrac 8 125, NQ.ofFrac 5 4, NQ.ofFrac 7 23,
    NQ.ofFrac 39 55, some (NQ.ofFrac 27013 230000)⟩

def transitionThirteenRows : List (ℕ × List Choice) := [
  (4, [⟨10, 1, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨6, 1, 0⟩, ⟨9, 1, 0⟩,
    ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨5, 1, 0⟩, ⟨8, 1, 0⟩, ⟨2, 3, 0⟩,
    ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨7, 1, 0⟩]),
  (6, [⟨11, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨6, 1, 0⟩,
    ⟨8, 1, 0⟩, ⟨10, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩,
    ⟨5, 1, 0⟩, ⟨7, 1, 0⟩, ⟨9, 1, 0⟩]),
  (12, [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩,
    ⟨4, 1, 0⟩, ⟨5, 1, 0⟩, ⟨6, 1, 0⟩, ⟨7, 1, 0⟩, ⟨8, 1, 0⟩,
    ⟨6, 2, 0⟩, ⟨10, 1, 0⟩, ⟨10, 2, 0⟩])]

theorem transitionThirteen_ok : ∀ r : Fin 13, 0 < r.val → 1 ∉ power 13 [0, r.val] 9 →
    ∃ row ∈ transitionThirteenRows, row.1 = r.val ∧
      supportScoreOK transitionThirteen [0, r.val] row.2 = true := by
  decide +kernel

end Erdos361.Certificates.Row26Left
