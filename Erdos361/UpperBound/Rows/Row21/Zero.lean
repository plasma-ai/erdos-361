module

public import Erdos361.UpperBound.Rows.Row21.Low

import Erdos361.UpperBound.Rows.Row13.Deletion
import Mathlib.Tactic.Linarith

/-!
# Row 21 at the zero scale

Deleting the members below `ε n` from a standing family of scale zero leaves a standing family of
scale `ε` whose profile is at least `P - ε` (`Erdos361.exists_deletedProfile`). For
`ε ≤ 11/500` below the excess, the deleted family still has an excess at `s`, which the small
positive scales exclude (`low_profile_le`).
-/

@[expose] public section

namespace Erdos361.Row21

open Shared

/-- **The zero scale.** Given the tripled-pair gate up to `11/500`, on multiples of 420 every
cutoff of `[3/10, 43/140]` has density at most `R(s)` at the scale zero. -/
theorem zeroScale {s : ℝ} (hl : 3 / 10 ≤ s) (hr : s ≤ 43 / 140)
    (htrip : TripledGateOn s 0 (11 / 500)) : ScaledPrefixBound 420 s (bound s) 0 0 := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass ha₀ _ ha₁ hex => ?_
  obtain rfl : a = 0 := le_antisymm ha₁ ha₀
  set ε := min (11 / 500) ((P s - bound s) / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  obtain ⟨S', P', hP', hmin', hle⟩ :=
    exists_deletedProfile hP (hclass.mono fun _ h => h.2) hε
  have hclass' : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S' n) :=
    (hclass.and hmin').mono fun _ h => ⟨h.1.1, h.2⟩
  have h := low_profile_le hl hr htrip hP' hclass' hε (min_le_left _ _)
  have hε₁ : ε ≤ (P s - bound s) / 2 := min_le_right _ _
  linarith [hle s]

end Erdos361.Row21
