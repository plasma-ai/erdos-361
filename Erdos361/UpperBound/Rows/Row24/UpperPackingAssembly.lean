module

public import Erdos361.UpperBound.Rows.Row24.PackingAssembly
import Erdos361.Certificates.Row24UpperPacking.UpperJoinData
import Mathlib.Tactic.Linarith

/-! # The completed Row 24 packing assembly -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared Certificates.Row24UpperPacking

/-- Row 24 on the ramp from `61/140` to `4/9`. -/
theorem holds : (⟨420, 61 / 140, 4 / 9, 5 / 11, -1 / 11⟩ : MiddleRow).Holds := by
  apply holds_of_upper_packing
  intro U S P a s hP h420 _ _ hs₁ ha haTop hUpper
  have ha₀ : 0 < a := by linarith
  have hp : ∀ᶠ n in U, 0 < leastPositive (S n) := by
    filter_upwards [hP.scale.eventually (lt_mem_nhds ha₀)] with n hn
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_div] at hn
    exact (lt_irrefl 0 hn)
  exact profile_le_aboveX7_of_checked hP (h420.and hp) checkedUpperCells_eq upperJoins_source
    upperJoins_ok (haTop.le.trans (min_le_left _ _)) (haTop.le.trans (min_le_right _ _)) hUpper

end Erdos361.Row24
