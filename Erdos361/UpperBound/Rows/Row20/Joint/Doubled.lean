module

public import Erdos361.UpperBound.Rows.Row20.Joint.Rows
public import Erdos361.UpperBound.Anchors.A15.DoubledLargePhysical

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The moving doubled cap from the same contracted prefix comparison -/

@[expose] public section

namespace Erdos361.Row20.Joint

/-- The doubled comparison uses the joint budget and the anchor excess.
The individual samples may extend through the moving cutoff. -/
theorem pairGateAt_of_smallDoubledTailCap (hsmall : A15.SmallDoubledTailCap) (t : ℝ) :
    PairGateAt t 2 (1 / 2) := by
  intro U S P a hP hclass ha _ hex u v hu _ hv _ hbudget
  by_contra! hviol
  have h420 := hclass.mono fun _ hn => hn.1
  have hfloor : (27 / 1000 : ℝ) ≤ a := ha
  have hstrict : a / 2 < windowMass P a u + windowMass P a v := by linarith
  obtain ⟨d, L, b, hd, hdb, hd420, hL₀, hL, hb, hc, htarget, htail⟩ :=
    A15.exists_small_contracted_doubled_tails_of_excess hP h420 hfloor hex hu hv
      (by simpa using hbudget) hstrict
  exact hex.not_ge (hsmall U S P a hP h420 hfloor d L b hd hdb hd420 hL₀ hL hb hc htarget htail)

end Erdos361.Row20.Joint
