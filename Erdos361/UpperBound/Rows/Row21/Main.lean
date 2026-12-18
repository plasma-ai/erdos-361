module

public import Erdos361.UpperBound.Rows.Row21.BridgePrefix
public import Erdos361.UpperBound.Rows.Row21.DoubledGate
public import Erdos361.UpperBound.Rows.Row21.LeftGrowth
public import Erdos361.UpperBound.Rows.Row21.Low
public import Erdos361.UpperBound.Rows.Row21.PureEight
public import Erdos361.UpperBound.Rows.Row21.R84
public import Erdos361.UpperBound.Rows.Row21.RightGrowth
public import Erdos361.UpperBound.Rows.Row21.RightWindows
public import Erdos361.UpperBound.Rows.Row21.Top
public import Erdos361.UpperBound.Rows.Row21.TripledGate
public import Erdos361.UpperBound.Rows.Row21.Zero
public import Erdos361.UpperBound.Rows.Row26.G27Terminal420

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 21 from its scale ranges

The ranges of `a` glue by `ScaledPrefixBound.of_cover`. Left of `7/23` they are `[0, 11/500]`,
`[11/500, s/11]`, `[s/11, s/10]`, `[s/10, 39/1000]`, `[39/1000, 33/800]`, `[33/800, 327/5000]`
and `[327/5000, s]`; right of it they are `[0, 11/500]`, `[11/500, s/11]`, `[s/11, s/10]`,
`[s/10, (4s - 1)/5]`, `[(4s - 1)/5, (6s - 1)/15]`, `[(6s - 1)/15, 63/1000]`,
`[63/1000, 327/5000]` and `[327/5000, s]`.
-/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared

/-- **The cutoffs left of `7/23`** from their seven ranges of scales. -/
theorem scaled_left {s : ℝ}
    (h₀ : ScaledPrefixBound 420 s (bound s) 0 (11 / 500))
    (h₁ : ScaledPrefixBound 420 s (bound s) (11 / 500) (s / 11))
    (h₂ : ScaledPrefixBound 420 s (bound s) (s / 11) (s / 10))
    (h₃ : ScaledPrefixBound 420 s (bound s) (s / 10) (39 / 1000))
    (h₄ : ScaledPrefixBound 420 s (bound s) (39 / 1000) (33 / 800))
    (h₅ : ScaledPrefixBound 420 s (bound s) (33 / 800) (327 / 5000))
    (h₆ : ScaledPrefixBound 420 s (bound s) (327 / 5000) s) :
    ScaledPrefixBound 420 s (bound s) 0 s := by
  refine ScaledPrefixBound.of_cover fun a ha₀ ha₁ => ?_
  rcases le_total a (11 / 500) with h | h
  · exact ⟨_, _, ha₀, h, h₀⟩
  rcases le_total a (s / 11) with h' | h'
  · exact ⟨_, _, h, h', h₁⟩
  rcases le_total a (s / 10) with h | h
  · exact ⟨_, _, h', h, h₂⟩
  rcases le_total a (39 / 1000) with h' | h'
  · exact ⟨_, _, h, h', h₃⟩
  rcases le_total a (33 / 800) with h | h
  · exact ⟨_, _, h', h, h₄⟩
  rcases le_total a (327 / 5000) with h' | h'
  · exact ⟨_, _, h, h', h₅⟩
  · exact ⟨_, _, h', ha₁, h₆⟩

/-- **The cutoffs right of `7/23`** from their eight ranges of scales. -/
theorem scaled_right {s : ℝ}
    (h₀ : ScaledPrefixBound 420 s (bound s) 0 (11 / 500))
    (h₁ : ScaledPrefixBound 420 s (bound s) (11 / 500) (s / 11))
    (h₂ : ScaledPrefixBound 420 s (bound s) (s / 11) (s / 10))
    (h₃ : ScaledPrefixBound 420 s (bound s) (s / 10) ((4 * s - 1) / 5))
    (h₄ : ScaledPrefixBound 420 s (bound s) ((4 * s - 1) / 5) ((6 * s - 1) / 15))
    (h₅ : ScaledPrefixBound 420 s (bound s) ((6 * s - 1) / 15) (63 / 1000))
    (h₆ : ScaledPrefixBound 420 s (bound s) (63 / 1000) (327 / 5000))
    (h₇ : ScaledPrefixBound 420 s (bound s) (327 / 5000) s) :
    ScaledPrefixBound 420 s (bound s) 0 s := by
  refine ScaledPrefixBound.of_cover fun a ha₀ ha₁ => ?_
  rcases le_total a (11 / 500) with h | h
  · exact ⟨_, _, ha₀, h, h₀⟩
  rcases le_total a (s / 11) with h' | h'
  · exact ⟨_, _, h, h', h₁⟩
  rcases le_total a (s / 10) with h | h
  · exact ⟨_, _, h', h, h₂⟩
  rcases le_total a ((4 * s - 1) / 5) with h' | h'
  · exact ⟨_, _, h, h', h₃⟩
  rcases le_total a ((6 * s - 1) / 15) with h | h
  · exact ⟨_, _, h', h, h₄⟩
  rcases le_total a (63 / 1000) with h' | h'
  · exact ⟨_, _, h, h', h₅⟩
  rcases le_total a (327 / 5000) with h | h
  · exact ⟨_, _, h', h, h₆⟩
  · exact ⟨_, _, h, ha₁, h₇⟩

/-- Row 21 holds on multiples of 420. -/
theorem holds :
    (⟨420, 3/10, 43/140, 4/11, -3/55⟩ : MiddleRow).Holds := by
  refine holds_of_scaled fun s hl hr => ?_
  rcases le_total s (7 / 23) with hs | hs
  · have hdoubled := doubledGate
    have htrip : TripledGateOn s 0 (s / 10) :=
      tripledGate hl (by linarith) le_rfl (by linarith)
    have htrip₀ := htrip.mono le_rfl (by linarith : (11 / 500 : ℝ) ≤ s / 10)
    have htop : TopGateOn s (11 / 500) (s / 11) :=
      topGate hl (by linarith) (by norm_num) (by linarith)
    exact scaled_left (low hl (by linarith) (zeroScale hl (by linarith) htrip₀) htrip₀)
      (lowEleven hl (by linarith) (htrip.mono (by norm_num) (by linarith)) htop)
      (lowTen hl hs hdoubled (htrip.mono (by linarith) le_rfl))
      (wedges hdoubled eighthWindowGate hl hs) (r84 (hdoubled.mono (by norm_num)) hl hs)
      (middle hdoubled bridgePrefix hl hs)
      (high hl (by linarith) s)
  · have hl' : 3 / 10 ≤ s := by linarith
    have htrip : TripledGateOn s 0 (s / 11) := tripledGate hl' hr le_rfl (by linarith)
    have htrip₀ := htrip.mono le_rfl (by linarith : (11 / 500 : ℝ) ≤ s / 11)
    have htop : TopGateOn s (11 / 500) (s / 11) :=
      topGate hl' hr (by norm_num) (by linarith)
    have hgrowth : ScaledPrefixBound 420 s (bound s) ((6 * s - 1) / 15) (63 / 1000) := by
      refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
      have hD := hclass.mono fun _ hn => hn.1
      exact hex.not_ge (rightGrowth_profile hP hD hs hr ha₀ ha₁
        (rightDoubledGate hP hD hs hr (by linarith) (by linarith) hex))
    exact scaled_right (low hl' hr (zeroScale hl' hr htrip₀) htrip₀)
      (lowEleven hl' hr (htrip.mono (by norm_num) le_rfl) htop) (rightTen hs hr)
      (rightWindows hs hr) (rightFourWindow hs hr) hgrowth (G27.terminal420_bound hs hr)
      (high hl' hr s)

end Erdos361.Row21
