module

public import Erdos361.UpperBound.Anchors.A15.DoubledResidual
public import Erdos361.UpperBound.Anchors.A15.DoubledThirteen
public import Erdos361.UpperBound.Anchors.A15.DoubledSeventeen
public import Erdos361.UpperBound.Anchors.A15.DoubledNineteen
public import Erdos361.UpperBound.Anchors.A15.DoubledComposite

/-! # The all-420 doubled gate at the geometric anchor -/

@[expose] public section

namespace Erdos361.A15

/-- The prime support checks and the two composite mixed words close the
five final exceptional doubled orders. -/
theorem residualDoubledTailCap : ResidualDoubledTailCap := by
  intro U S P a hP hclass ha d L b hd hL₀ hL hmiss hc hb htail
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | hcomp
  · exact profile_le_of_prime_doubled_tail (by decide) normalized_thirteen_doubled_tail_cap
      hP ha L b hL₀ hL hmiss hb htail
  · exact profile_le_of_prime_doubled_tail (by decide) normalized_seventeen_doubled_tail_cap
      hP ha L b hL₀ hL hmiss hb htail
  · exact profile_le_of_prime_doubled_tail (by decide) normalized_nineteen_doubled_tail_cap
      hP ha L b hL₀ hL hmiss hb htail
  · exact profile_le_of_composite_doubled_tail hcomp hP ha L b hL₀ hL hc htail hclass hb

/-- The physical prefix cap holds at all bounded contracted doubled orders. -/
theorem smallDoubledTailCap : SmallDoubledTailCap :=
  smallDoubledTailCap_of_residualDoubledTailCap residualDoubledTailCap

/-- The doubled-pair gate on the class of multiples of 420. -/
theorem doubledGate : DoubledGate := doubledGate_of_smallDoubledTailCap smallDoubledTailCap

end Erdos361.A15
