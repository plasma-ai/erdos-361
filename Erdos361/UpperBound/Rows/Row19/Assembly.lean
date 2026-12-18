module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Rows.Row19.Cutoffs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Assemble the scale and cutoff rectangles of middle row 19 -/

@[expose] public section

namespace Erdos361.Row19

/-- The low endpoint of the intermediate-scale ledgers. -/
noncomputable def ledgerStart : ℝ := 23 / 625

/-- The right endpoint of the collar transferred from the left anchor. -/
noncomputable def leftCollarEnd : ℝ := 2 / 9 + 11 / 200000

/-- The left endpoint of the collar transferred from `5/22`. -/
noncomputable def middleCollarStart : ℝ := 5 / 22 - 11 / 7500

/-- The remaining scale-restricted upper bounds used by the row 19 cover. -/
structure PrefixInputs : Prop where
  /-- The small-scale phase integral on the entire cutoff band. -/
  small : ∀ s : ℝ, 2 / 9 ≤ s → s ≤ 19 / 80 → ScaledPrefixBound 420 s (ramp s) 0 (1 / 50)
  /-- The `2/7` phase cap range. -/
  pairedSmall : ∀ s : ℝ, 2 / 9 ≤ s → s ≤ 19 / 80 →
    ScaledPrefixBound 420 s (ramp s) (1 / 50) (1 / 45)
  /-- The `3/11` phase cap range. -/
  paired : ∀ s : ℝ, 2 / 9 ≤ s → s ≤ 19 / 80 →
    ScaledPrefixBound 420 s (ramp s) (1 / 45) ledgerStart
  /-- The intermediate-scale left anchor. -/
  leftAnchor : ScaledPrefixBound 420 leftCollarEnd (1 / 30) ledgerStart (1 / 10)
  /-- The first ledger between the two left collars. -/
  first : ∀ s : ℝ, leftCollarEnd ≤ s → s ≤ middleCollarStart →
    ScaledPrefixBound 420 s (ramp s) ledgerStart (5 / 66)
  /-- The upper-scale cover on the left, including its terminal sixfold range. -/
  leftHigh : ∀ s : ℝ, 2 / 9 ≤ s → s ≤ 5 / 22 →
    ScaledPrefixBound 420 s (ramp s) (5 / 66) (1 / 10)
  /-- The middle anchor that supplies the collar across the cutoff `5/22`. -/
  middleAnchor : ScaledPrefixBound 420 (5 / 22) (ramp (5 / 22) - 1 / 2500) ledgerStart (2 / 25)
  /-- The short upper-scale cutoff band from the outer ledger. -/
  collarHigh : ∀ s : ℝ, 5 / 22 ≤ s → s ≤ 41 / 180 →
    ScaledPrefixBound 420 s (ramp s) (2 / 25) (1 / 10)
  /-- The middle ledger and its cutoff collars. -/
  middleLow : ∀ s : ℝ, 41 / 180 ≤ s → s ≤ 4 / 17 →
    ScaledPrefixBound 420 s (ramp s) ledgerStart (2 / 25)
  /-- The middle extension at larger minima. -/
  middleHigh : ∀ s : ℝ, 41 / 180 ≤ s → s ≤ 4 / 17 →
    ScaledPrefixBound 420 s (ramp s) (2 / 25) (1 / 10)
  /-- The right gap including the exceptional scale interval and its repair. -/
  rightLow : ∀ s : ℝ, 4 / 17 ≤ s → s ≤ 19 / 80 →
    ScaledPrefixBound 420 s (ramp s) ledgerStart (2 / 25)
  /-- The upper-scale right cutoff bands from the outer ledger. -/
  rightHigh : ∀ s : ℝ, 4 / 17 ≤ s → s ≤ 19 / 80 →
    ScaledPrefixBound 420 s (ramp s) (2 / 25) (1 / 10)

/-- The short ranges, certified rectangles and the Trim range jointly cover all minima. -/
theorem scaled_all_of_inputs (h : PrefixInputs) {s : ℝ} (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) :
    ScaledPrefixBound 420 s (ramp s) 0 s := by
  apply ScaledPrefixBound.of_cover
  intro a ha₀ has
  rcases le_or_gt a (1 / 50) with ha | ha
  · exact ⟨_, _, ha₀, ha, h.small s hs hs'⟩
  rcases le_or_gt a (1 / 45) with ha' | ha'
  · exact ⟨_, _, ha.le, ha', h.pairedSmall s hs hs'⟩
  rcases le_or_gt a ledgerStart with ha'' | ha''
  · exact ⟨_, _, ha'.le, ha'', h.paired s hs hs'⟩
  rcases le_or_gt (1 / 10) a with hhigh | hhigh
  · exact ⟨_, _, hhigh, has, scaled_trim hs hs'⟩
  rcases le_or_gt s leftCollarEnd with hleft | hleft
  · have hvalue : 1 / 30 ≤ ramp s := by unfold ramp; linarith
    exact ⟨_, _, ha''.le, hhigh.le, (cutoff_le h.leftAnchor hleft).mono hvalue le_rfl le_rfl⟩
  rcases le_or_gt s middleCollarStart with hfirst | hfirst
  · rcases le_or_gt a (5 / 66) with hlow | hlow
    · exact ⟨_, _, ha''.le, hlow, h.first s hleft.le hfirst⟩
    · have hcut : s ≤ 5 / 22 := hfirst.trans (by norm_num [middleCollarStart])
      exact ⟨_, _, hlow.le, hhigh.le, h.leftHigh s hs hcut⟩
  rcases le_or_gt s (41 / 180) with hcollar | hcollar
  · rcases le_or_gt a (2 / 25) with hlow | hlow
    · have hlo := hfirst.le
      norm_num [middleCollarStart] at hlo
      exact ⟨_, _, ha''.le, hlow, collar h.middleAnchor (by linarith)
        (hcollar.trans (by norm_num))⟩
    · rcases le_or_gt s (5 / 22) with hcut | hcut
      · exact ⟨_, _, (by norm_num : (5 : ℝ) / 66 ≤ 2 / 25).trans hlow.le, hhigh.le,
          h.leftHigh s hs hcut⟩
      · exact ⟨_, _, hlow.le, hhigh.le, h.collarHigh s hcut.le hcollar⟩
  rcases le_or_gt s (4 / 17) with hmid | hmid
  · rcases le_or_gt a (2 / 25) with hlow | hlow
    · exact ⟨_, _, ha''.le, hlow, h.middleLow s hcollar.le hmid⟩
    · exact ⟨_, _, hlow.le, hhigh.le, h.middleHigh s hcollar.le hmid⟩
  rcases le_or_gt a (2 / 25) with hlow | hlow
  · exact ⟨_, _, ha''.le, hlow, h.rightLow s hmid.le hs'⟩
  · exact ⟨_, _, hlow.le, hhigh.le, h.rightHigh s hmid.le hs'⟩

/-- The row 19 cutoff interval follows from the remaining scale-restricted upper bounds. -/
theorem holds_of_inputs (h : PrefixInputs) :
    (⟨420, 2 / 9, 19 / 80, 3 / 11, -3 / 110⟩ : MiddleRow).Holds := by
  intro s hs hs'
  norm_num at hs hs'
  have hs₀ : 0 ≤ s := by linarith
  have hs₁ : s ≤ 1 := by linarith
  have hv : 0 ≤ ramp s := by unfold ramp; linarith
  simpa [ramp, sub_eq_add_neg, neg_div] using
    (scaled_all_of_inputs h hs hs').middleThreshold le_rfl le_rfl hs₀ hs₁ hv

end Erdos361.Row19
