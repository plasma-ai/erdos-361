module

public import Erdos361.Certificates.Row25PairExceptions.Checker
import Erdos361.Certificates.Row25PairExceptions.Data

/-! # The exceptional pair orders of the row 25 top cap

`Erdos361.Row25.pair_cap` uses the two coset checks `eight_hits` and `nine_hits`.
At order 8 every nonzero `j` reaches the target `4` in four slots
from `{0, j}`, and at order 9 every nonzero `j` and third label `v` reach both targets `3` and
`6` in three slots from `{0, j, v}` and one from `{0, j}`. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Certificates.Row25PairExceptions

/-- The case list of order 8 holds every nonzero label. -/
private theorem mem_eightCases : ∀ j : ZMod 8, j ≠ 0 → (j.val, j.val, 4) ∈ eightCases := by
  decide

/-- The case list of order 9 holds every pair of distinct nonzero labels at both targets. -/
private theorem mem_nineCases : ∀ j v : ZMod 9, j ≠ 0 → v ≠ 0 → v ≠ j →
    (j.val, v.val, 3) ∈ nineCases ∧ (j.val, v.val, 6) ∈ nineCases := by
  decide

/-- **Order 8.** Four slots from `{0, j}` reach the target `4`. -/
theorem eight_hits : ∀ j : ZMod 8, j ≠ 0 →
    (4 : ZMod 8) ∈ (({0, j} : Finset (ZMod 8)) + {0, j}) + ({0, j} + {0, j}) := by
  intro j hj
  have h := coverOK_sound eight_ok (mem_eightCases j hj)
  have hlong : ({0, j, j} : Finset (ZMod 8)) = {0, j} := by
    ext x
    simp
  rwa [ZMod.natCast_zmod_val, hlong, Nat.cast_ofNat] at h

/-- **Order 9.** Three slots from `{0, j, v}` and one from `{0, j}` reach both targets `3` and
`6`. -/
theorem nine_hits : ∀ j v : ZMod 9, j ≠ 0 → v ≠ 0 → v ≠ j →
    (3 : ZMod 9) ∈ (({0, j, v} : Finset (ZMod 9)) + {0, j, v}) + ({0, j, v} + {0, j}) ∧
    (6 : ZMod 9) ∈ (({0, j, v} : Finset (ZMod 9)) + {0, j, v}) + ({0, j, v} + {0, j}) := by
  intro j v hj hv hvj
  obtain ⟨h₃, h₆⟩ := mem_nineCases j v hj hv hvj
  have h₃' := coverOK_sound nine_ok h₃
  have h₆' := coverOK_sound nine_ok h₆
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_ofNat] at h₃' h₆'
  exact ⟨h₃', h₆'⟩

end Erdos361.Certificates.Row25PairExceptions
