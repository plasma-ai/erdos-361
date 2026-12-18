module

public import Erdos361.UpperBound.Rows.Row20.Dense
public import Erdos361.UpperBound.Rows.Row20.DensePhysical
public import Erdos361.UpperBound.Rows.Row20.Exterior
public import Erdos361.UpperBound.Rows.Row20.ExteriorDonor
public import Erdos361.UpperBound.Rows.Row20.Joint.Doubled
public import Erdos361.UpperBound.Rows.Row20.Joint.DonorRows
public import Erdos361.UpperBound.Rows.Row20.LowerExteriorReceiver
public import Erdos361.UpperBound.Rows.Row20.ShortUniform
public import Erdos361.UpperBound.Rows.Row20.ShortSixfold
public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep
public import Erdos361.UpperBound.Rows.Row20.QuarterReceivers
public import Erdos361.UpperBound.Rows.Row20.SmallTripledPhysical
public import Erdos361.UpperBound.Rows.Row20.SmallTripledCaps
public import Erdos361.Certificates.Row20SmallMesh.Data
public import Erdos361.UpperBound.Anchors.A15.HighDonor
public import Erdos361.UpperBound.Anchors.A15.DoubledGate
public import Erdos361.UpperBound.Anchors.A15.PureSixGates
import Erdos361.UpperBound.Anchors.A15.ExteriorPair
import Erdos361.UpperBound.Rows.Row20.AnchorTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The affine order-eleven upper bound on multiples of 420 -/

@[expose] public section

open Filter

namespace Erdos361.Row20

/-- The dense-prefix alternatives in the short range. The cases available on multiples of
4620 obey the inherited dense bound at the join. The additional cases supply the support and
width data for the dense-prefix certificate. -/
def ShortDenseCases : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a t : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      shortStart ≤ a → a ≤ middleStart → 1 / 30 ≤ t → t ≤ anchor → sparseScore t < P t →
      P anchor ≤ benchmark ∨ ∃ d b E w, DenseAnchorWidths P d b E w

/-- The checked additional dense supports turn the short-range alternatives into the sparse
upper through the geometric join. -/
theorem short_sparse_of_dense_cases (hdense : ShortDenseCases) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha₀ : shortStart ≤ a)
    (ha₁ : a ≤ middleStart) (ht₀ : 1 / 30 ≤ t) (ht₁ : t ≤ anchor)
    (hex : benchmark < P anchor) : P t ≤ sparseScore t := by
  apply le_of_not_gt
  intro hlarge
  rcases hdense U S P a t hP hS ha₀ ha₁ ht₀ ht₁ hlarge with hcap | ⟨d, b, E, w, h⟩
  · exact hex.not_ge hcap
  · exact hex.not_ge (anchor_le_of_dense_widths (d := d) (b := b) (E := E) (w := w) h)

/-- The fixed conductor and width proof discharges the short dense cases. -/
theorem shortDenseCases : ShortDenseCases := by
  intro U S P a t hP hS ha₀ _ ht₀ ht₁ hlarge
  left
  apply le_of_not_gt
  intro hex
  exact hlarge.not_ge (short_sparse_at_anchor hP (hS.mono fun _ hn => hn.1) ha₀ hex ht₀ ht₁)

/-- The short-range sparse bound only needs to reach the anchor. -/
def ShortSparsePrefixAt (s : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      shortStart ≤ a → a ≤ middleStart → ramp s < P s → benchmark < P anchor →
      ∀ t, 1 / 30 ≤ t → t ≤ anchor → P t ≤ sparseScore t

/-- A sparse bound through the counting cutoff also reaches the anchor when it is lower. -/
theorem shortSparse_of_sparse {s : ℝ} (hs : anchor ≤ s) (h : SparsePrefixAt s) : ShortSparsePrefixAt s :=
  fun U S P a hP hS _ _ hex _ t ht₀ ht₁ => h U S P a hP hS hex t ht₀ (ht₁.trans hs)

/-- The  reverse-window cover, using 35 and 3 fixed cells and 15 and 38 moving cells.
The sparse input is only required through the join. -/
def ShortReverseWindowsAt (s : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      shortStart ≤ a → a ≤ middleStart → benchmark < P anchor →
      (∀ t, 1 / 30 ≤ t → t ≤ anchor → P t ≤ sparseScore t) →
      P anchor ≤ benchmark ∨ P s ≤ ramp s

/-- The  reverse-window cover for every cutoff of the ramp. -/
def ShortReverseWindows : Prop := ∀ s, left ≤ s → s ≤ right → ShortReverseWindowsAt s

/-- The analytic short comparison supplies the reverse-window cover from the
ramp tripled cap. -/
theorem shortReverseWindows : ShortReverseWindows := by
  intro s hs₀ hs₁ U S P a hP hS ha₀ ha₁ hex _
  exact Or.inr (shortUniform_of_gates Joint.rampTripledGate.short shortStrongSixfold
    hP hS ha₀ ha₁ hs₀ hs₁ hex)

/-- The tiny, small and short reverse-window ranges at a specified cutoff. -/
theorem scaled_below_middle {s : ℝ} (hs₀ : left ≤ s) (hs₁ : s ≤ right)
    (htiny : TinyReverseRemainderAt s) (hsmall : SmallReverseWindowsAt s)
    (hshort : ShortReverseWindowsAt s) :
    ScaledPrefixBound 420 s (ramp s) 0 middleStart := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha₀ _ ha₁ hex
  have hexA := anchor_excess_of_ramp_excess hP.toIsProfile hs₀ hs₁ hex
  have hsparse := sparsePrefix s hs₀ hs₁
  by_cases h₁ : a ≤ 1 / 135
  · exact hex.not_ge ((scaled_tiny hsparse htiny hs₀ hs₁).profile_le hP hS ha₀ h₁)
  by_cases h₂ : a ≤ shortStart
  · exact hexA.not_ge (hsmall U S P a hP hS (le_of_not_ge h₁) h₂ hex hexA
      (hsparse U S P a hP hS hex))
  rcases hshort U S P a hP hS (le_of_not_ge h₂) ha₁ hexA
    (fun _ => short_sparse_at_anchor hP (hS.mono fun _ hn => hn.1) (le_of_not_ge h₂) hexA)
    with hcap | hcap
  · exact hexA.not_ge hcap
  · exact hex.not_ge hcap

/-- The exterior donor and reflected receiver comparisons through `S / 3`. -/
def ExteriorDonorBound : Prop := ScaledPrefixBound 420 anchor benchmark exteriorStart (anchor / 3)

/-- The exterior support and affine checks between the doubled windows and the terminal
centered windows. -/
def ExteriorMiddleBound : Prop := ScaledPrefixBound 420 anchor benchmark (3 / 28) (9 / 65)

/-- The exterior inputs and the centered and doubled windows cover all exterior scales. -/
theorem anchor_exterior (hdonor : ExteriorDonorBound) (hdouble : A15.DoubledGate) :
    ScaledPrefixBound 420 anchor benchmark exteriorStart anchor := by
  apply ScaledPrefixBound.of_cover
  intro a ha₀ ha₁
  by_cases h₁ : a ≤ anchor / 3
  · exact ⟨_, _, ha₀, h₁, hdonor⟩
  by_cases h₂ : a ≤ 3 / 28
  · exact ⟨_, _, le_of_not_ge h₁, h₂, A15.exteriorPair hdouble⟩
  by_cases h₃ : a ≤ 9 / 65
  · exact ⟨_, _, le_of_not_ge h₂, h₃, anchor_middle_exterior hdouble⟩
  exact ⟨_, _, le_of_not_ge h₃, ha₁, anchor_upper_exterior⟩

/-- The two pair comparisons give the full physical joint cover. -/
theorem joint_profileRows (htripled : Joint.RampTripledGate) : Joint.ProfileRows := by
  intro s hs₀ hs₁
  have hmax : max anchor s ≤ right := max_le (by norm_num [anchor, right]) hs₁
  exact Joint.profileRowsOn_of_pairGates hs₀ hs₁ (fun _ hc => hc)
    (Joint.pairGateAt_of_smallDoubledTailCap A15.smallDoubledTailCap _) (htripled.joint.restrict hmax)

/-- The all-scale bound for the order-eleven ramp, with both divisibility cases
covered on the single arithmetic class of multiples of 420. -/
theorem scaled_all {s : ℝ} (hs₀ : left ≤ s) (hs₁ : s ≤ right) :
    ScaledPrefixBound 420 s (ramp s) 0 s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha₀ _ _ hex
  have hexA := anchor_excess_of_ramp_excess hP.toIsProfile hs₀ hs₁ hex
  have haZero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  by_cases h₃ : a ≤ middleStart
  · have hsmall := smallReverseWindowsAt_of_mesh hs₀ Erdos361.Certificates.Row20SmallMesh.cover
      (smallMeshTripledAt_of_caps (smallTripledCapsAt_small hs₀ hs₁)) smallMeshSixfold
    have htiny := tinyTripledGateAt_of_caps (smallTripledCapsAt_tiny hs₀ hs₁)
    have hlow := scaled_below_middle hs₀ hs₁ (tinyReverseRemainder_of_gate htiny)
      hsmall (shortReverseWindows s hs₀ hs₁)
    exact hex.not_ge (hlow.profile_le hP hS ha₀ h₃)
  by_cases h₄ : a ≤ highStart
  · exact hex.not_ge ((Joint.scaled_middle (joint_profileRows Joint.rampTripledGate) hs₀ hs₁).profile_le
      hP hS (le_of_not_ge h₃) h₄)
  by_cases h₅ : a ≤ exteriorStart
  · have hhigh := A15.highScaleBound
    exact hexA.not_ge (ScaledPrefixBound.profile_le hhigh hP hS (le_of_not_ge h₄) h₅)
  by_cases h₆ : a ≤ anchor
  · have htail := anchor_exterior lowerExterior A15.doubledGate
    exact hexA.not_ge (htail.profile_le hP hS (le_of_not_ge h₅) h₆)
  rw [haZero anchor (le_of_not_ge h₆)] at hexA
  norm_num [benchmark] at hexA

/-- Row 20 of the middle upper certificate. -/
theorem holds : (⟨420, 83/280, 3/10, 3/11, -3/110⟩ : MiddleRow).Holds :=
  holds_of_scaled (fun _ => scaled_all)

end Erdos361.Row20
