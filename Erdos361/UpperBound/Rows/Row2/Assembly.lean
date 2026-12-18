module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Anchors.A15.Statement
public import Erdos361.UpperBound.Rows.Row2.Dense
public import Erdos361.UpperBound.Rows.Row2.Dual.Cover
public import Erdos361.UpperBound.Rows.Row2.ZeroScale
public import Erdos361.UpperBound.Rows.Row2.Tripled
public import Erdos361.UpperBound.Anchors.A15.DoubledGate
import Erdos361.UpperBound.Anchors.A15.HighDonor
import Erdos361.UpperBound.Anchors.A15.ExteriorPair
import Erdos361.UpperBound.Rows.Row2.Terminal
import Erdos361.UpperBound.Rows.Row2.TripledEight
import Erdos361.UpperBound.Rows.Row2.TripledFinite
import Erdos361.UpperBound.Rows.Row20.AnchorTail
import Erdos361.UpperBound.Rows.Row20.LowerExteriorReceiver
import Erdos361.UpperBound.Rows.Row20.QuarterReceivers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Combining the five scale ranges of middle row 2 -/

@[expose] public section

namespace Erdos361.Row2

/-- The closed short, reverse, dual, high and exterior scale ranges cover the row. -/
theorem scaledPrefixBound_of_five_ranges
    (hshort : ScaledPrefixBound 4620 cutoff bound 0 shortEnd)
    (hreverse : ScaledPrefixBound 4620 cutoff bound shortEnd (cutoff / 11))
    (hdual : ScaledPrefixBound 4620 cutoff bound dualStart highStart)
    (hhigh : ScaledPrefixBound 420 cutoff bound highStart exteriorStart)
    (hexterior : ScaledPrefixBound 420 cutoff bound exteriorStart cutoff) :
    ScaledPrefixBound 4620 cutoff bound 0 cutoff := by
  apply ScaledPrefixBound.of_cover
  intro a ha hs
  rcases le_or_gt a shortEnd with h | h
  · exact ⟨0, shortEnd, ha, h, hshort⟩
  rcases le_or_gt a (cutoff / 11) with h' | h'
  · exact ⟨shortEnd, cutoff / 11, h.le, h', hreverse⟩
  rcases le_or_gt a highStart with he | he
  · have hd : dualStart ≤ cutoff / 11 := by norm_num [dualStart, cutoff]
    exact ⟨dualStart, highStart, hd.trans h'.le, he, hdual⟩
  rcases le_or_gt a exteriorStart with ht | ht
  · exact ⟨highStart, exteriorStart, he.le, ht, hhigh.restrict (by decide)⟩
  · exact ⟨exteriorStart, cutoff, ht.le, hs, hexterior.restrict (by decide)⟩

/-- A full-scale prefix estimate implies the exact tuple of middle row 2. -/
theorem holds_of_scaledPrefixBound (h : ScaledPrefixBound 4620 cutoff bound 0 cutoff) :
    (⟨4620, 921 / 3080, 921 / 3080, 0, 3 / 56⟩ : MiddleRow).Holds := by
  apply (middleRow_point_iff _ _ _).mpr
  have hbound := h.middleThreshold le_rfl le_rfl (by norm_num [cutoff])
    (by norm_num [cutoff]) (by norm_num [bound])
  simpa [cutoff, bound] using hbound

/-- The terminal theorem reduces the exterior input for row 2 to scales through `1/7`. -/
theorem holds_of_five_ranges
    (hshort : ScaledPrefixBound 4620 cutoff bound 0 shortEnd)
    (hreverse : ScaledPrefixBound 4620 cutoff bound shortEnd (cutoff / 11))
    (hdual : ScaledPrefixBound 4620 cutoff bound dualStart highStart)
    (hhigh : ScaledPrefixBound 420 cutoff bound highStart exteriorStart)
    (hexterior : ScaledPrefixBound 420 cutoff bound exteriorStart (1 / 7)) :
    (⟨4620, 921 / 3080, 921 / 3080, 0, 3 / 56⟩ : MiddleRow).Holds := by
  apply holds_of_scaledPrefixBound
    (scaledPrefixBound_of_five_ranges hshort hreverse hdual hhigh ?_)
  apply ScaledPrefixBound.of_cover
  intro a ha hs
  rcases le_or_gt a (1 / 7) with h | h
  · exact ⟨exteriorStart, 1 / 7, ha, h, hexterior⟩
  · exact ⟨1 / 7, cutoff, h.le, hs, terminal⟩

/-- Middle row 2 follows from the profile gates and scale-restricted bounds. -/
theorem holds : (⟨4620, 921 / 3080, 921 / 3080, 0, 3 / 56⟩ : MiddleRow).Holds := by
  have hdeepTripled := tripledWindowGate_of_remaining remainingTripledCaps
  have hhighBound := A15.highScaleBound
  have hreverse : TripledWindowGate shortEnd (cutoff / 11) (179 / 500) := by
    intro U S P a hP hS ha hal har hex
    exact hdeepTripled U S P a hP hS ha hal (har.trans (by norm_num [cutoff, highStart])) hex
  have hdualTripled : TripledWindowGate dualStart highStart (359 / 1000) := by
    intro U S P a hP hS ha hal har hex t u ht hu htc huc hbudget
    have h := hdeepTripled U S P a hP hS ha
      ((show shortEnd ≤ dualStart by norm_num [shortEnd, dualStart]).trans hal) har hex t u ht hu htc huc hbudget
    linarith
  apply holds_of_five_ranges (smallRange sparsePrefix finiteTripledGate) (reverseRange hreverse)
    (Dual.scaled_dual A15.doubledGate hdualTripled) hhighBound
  apply ScaledPrefixBound.of_cover
  intro a ha hs
  rcases le_or_gt a (cutoff / 3) with h | h
  · exact ⟨exteriorStart, cutoff / 3, ha, h, Row20.lowerExterior⟩
  rcases le_or_gt a (3 / 28) with h' | h'
  · exact ⟨cutoff / 3, 3 / 28, h.le, h', A15.exteriorPair A15.doubledGate⟩
  rcases le_or_gt a (9 / 65) with ht | ht
  · exact ⟨3 / 28, 9 / 65, h'.le, ht, Row20.anchor_middle_exterior A15.doubledGate⟩
  exact ⟨9 / 65, cutoff, ht.le, hs.trans (by norm_num [cutoff]), Row20.anchor_upper_exterior⟩

end Erdos361.Row2
