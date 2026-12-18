module

public import Erdos361.UpperBound.Anchors.A15.HighTrim
public import Erdos361.UpperBound.Anchors.A15.PureSixProfile
public import Erdos361.UpperBound.Rows.Row20.SmallMesh

import Mathlib.Tactic.NormNum

/-! # The ordinary pure-six projections used in the high and small scale ranges -/

@[expose] public section

namespace Erdos361.A15

open Row20

/-- The ordinary physical pure-six theorem supplies the high shell's projected gate. -/
theorem highPureSixGate : HighPureSixGate := by
  intro U S P a hP hclass ha₀ ha₁ hex t ht _ hbudget
  have h₀ : (1 / 135 : ℝ) ≤ highStart := by norm_num [highStart]
  have h₁ : exteriorStart ≤ 11 / 49 := by norm_num [exteriorStart]
  have hcap := ordinary420_pureSix hP hclass (h₀.trans ha₀) (ha₁.trans h₁) hex ht hbudget
  linarith only [hcap]

end Erdos361.A15

namespace Erdos361.Row20

/-- The ordinary physical pure-six theorem supplies the unpaired small-mesh windows. -/
theorem smallMeshSixfold : SmallMeshSixfold := by
  intro U S P a hP hclass ha₀ ha₁ hex t ht _ hbudget
  have h₁ : shortStart ≤ 11 / 49 := by norm_num [shortStart]
  have hcap := A15.ordinary420_pureSix hP hclass ha₀ (ha₁.trans h₁) hex ht hbudget
  linarith only [hcap]

end Erdos361.Row20
