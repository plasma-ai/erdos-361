module

public import Erdos361.UpperBound.Rows.Row20.Main
public import Erdos361.UpperBound.Anchors.A16.Lower
public import Erdos361.UpperBound.Anchors.A16.Terminal
public import Erdos361.UpperBound.Anchors.A16.Top
public import Erdos361.UpperBound.Rows.Row20.ShortFixed
import Mathlib.Tactic.NormNum

/-! # The order-eleven anchor at three tenths -/

@[expose] public section

namespace Erdos361.A16

open Row20 Row20.Joint
open Erdos361.Certificates

/-- The joint certificates on the last cutoff slab, which reaches `3/10`. -/
def endpointCells : List Cell := slab22.select cells

/-- The last cutoff slab covers all middle minimum scales at `3/10`. -/
theorem endpoint_cover {a : ℝ} (ha₀ : middleStart ≤ a) (ha₁ : a ≤ highStart) :
    ∃ c ∈ endpointCells, (c.sLo.val : ℝ) ≤ right ∧ right ≤ c.sHi.val ∧
      (c.aLo.val : ℝ) ≤ a ∧ a ≤ c.aHi.val := by
  exact scaleCover_sound (by norm_num [slab22, NQ.val, NQ.den, right])
    (by norm_num [slab22, NQ.val, NQ.den, right])
    (by simpa [NQ.val_ofFrac, highStart] using ha₁)
    endpointCells (NQ.ofFrac 27 1000) (by simpa [NQ.val_ofFrac, middleStart] using ha₀)
    (by norm_num [NQ.val_ofFrac]) slab22_ok

/-- The endpoint uses the same checked duals as Row 20, restricted to the last slab. -/
theorem scaled_middle (h : ProfileRowsOn right endpointCells) :
    ScaledPrefixBound 420 right (ramp right) middleStart highStart :=
  scaled_middle_of_cover (by norm_num [left, right]) le_rfl
    (fun _ hc => Slab.mem_of_select hc) (fun _ => endpoint_cover) h

/-- The two pair comparisons give the endpoint physical rows. -/
theorem joint_profileRows (htripled : RampTripledGate) :
    ProfileRowsOn right endpointCells := by
  have hmax : max anchor right ≤ right := max_le (by norm_num [anchor, right]) le_rfl
  exact profileRowsOn_of_pairGates (by norm_num [left, right]) le_rfl
    (fun _ hc => Slab.mem_of_select hc) (pairGateAt_of_smallDoubledTailCap A15.smallDoubledTailCap _)
    (htripled.joint.restrict hmax)

/-- The A16 endpoint in the scale-restricted form used by Row 21. -/
theorem scaledPrefixBound : ScaledPrefixBound 420 (3 / 10) (3 / 55) 0 (3 / 10) := by
  have hleft : left ≤ right := by norm_num [left, right]
  have hramp : ramp right = 3 / 55 := by norm_num [ramp, right]
  have htripled := rampTripledGate
  change ScaledPrefixBound 420 right (3 / 55) 0 right
  apply ScaledPrefixBound.of_cover
  intro a ha₀ ha₁
  by_cases hmiddle : a ≤ middleStart
  · refine ⟨_, _, ha₀, hmiddle, ?_⟩
    rw [← hramp]
    have hsmall := smallReverseWindowsAt_of_mesh hleft Row20SmallMesh.cover
      (smallMeshTripledAt_of_caps (smallTripledCapsAt_small hleft le_rfl)) smallMeshSixfold
    have hshort : ShortReverseWindowsAt right := by
      intro U S P a hP hS ha₀ ha₁ hex _
      exact Or.inr (shortEndpoint_of_tripled htripled.short hP hS ha₀ ha₁ hex)
    exact scaled_below_middle hleft le_rfl
      (tinyReverseRemainder_of_gate (tinyTripledGateAt_of_caps (smallTripledCapsAt_tiny hleft le_rfl))) hsmall hshort
  by_cases hhigh : a ≤ highStart
  · exact ⟨_, _, le_of_not_ge hmiddle, hhigh, hramp ▸ scaled_middle (joint_profileRows htripled)⟩
  by_cases hexterior : a ≤ exteriorStart
  · have hhighBound := A15.highScaleBound
    exact ⟨_, _, le_of_not_ge hhigh, hexterior, hramp ▸ scaled_ramp_of_anchor hleft le_rfl hhighBound⟩
  by_cases hdonor : a ≤ anchor / 3
  · exact ⟨_, _, le_of_not_ge hexterior, hdonor,
      hramp ▸ scaled_ramp_of_anchor hleft le_rfl Row20.lowerExterior⟩
  by_cases hlower : a ≤ 3 / 28
  · exact ⟨_, _, le_of_not_ge hdonor, hlower, lowerExterior⟩
  by_cases hreceiver : a ≤ 9 / 65
  · exact ⟨_, _, le_of_not_ge hlower, hreceiver,
      hramp ▸ scaled_ramp_of_anchor hleft le_rfl (anchor_middle_exterior A15.doubledGate)⟩
  by_cases hterminal : a ≤ 213 / 1505
  · exact ⟨_, _, le_of_not_ge hreceiver, hterminal, upperExterior⟩
  exact ⟨_, _, le_of_not_ge hterminal, ha₁, terminal⟩

/-- The A16 bound in the full middle-threshold form. -/
theorem middleThreshold : MiddleThreshold 420 (3 / 10) (3 / 55) :=
  scaledPrefixBound.middleThreshold le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)

end Erdos361.A16
