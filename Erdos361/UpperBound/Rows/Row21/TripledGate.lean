module

public import Erdos361.UpperBound.Rows.Row21.Low
public import Erdos361.UpperBound.Rows.Row21.TripledWidths

import Erdos361.UpperBound.Anchors.A16.Main
import Erdos361.UpperBound.Rows.Row26.TripledEight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The short tripled gate -/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared

/-- The order-eight comparison with the row 21 benchmark. -/
theorem profile_le_of_orderEight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t u : ℝ} (Q : Row20.ActualShortTripledPair U S P a t u 8) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 25)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 43 / 140) (hu : u ≤ s) : P s ≤ bound s := by
  rcases hs₀.eq_or_lt with hs₀ | hs₀
  · subst s
    have h := A16.scaledPrefixBound.profile_le hP hclass ha₀ (by linarith)
    unfold bound
    linarith only [h]
  have h := Row26.profile_le_of_orderEight Q.orderEight hP (hclass.mono fun _ h => h.1)
    (hclass.mono fun _ h => h.2) ha₁ hs₀ hs₁ hu
  unfold bound
  linarith only [h, hs₁]

/-- The tripled gate at all row 21 cutoffs through scale `39/1000`. -/
theorem tripledGate {s lo hi : ℝ} (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 43 / 140)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 39 / 1000) :
    TripledGateOn s lo hi := by
  intro U S P a hP hclass ha₀ ha₁ hex t u ht htu hu hb hsum
  rcases (hlo.trans ha₀).eq_or_lt with ha | ha
  · subst a
    simp [windowMass]
  by_contra hle
  obtain ⟨e, ⟨Q⟩⟩ := Row20.exists_actualShortTripledPair hP ha hclass ht htu hb (not_le.mp hle)
  apply hex.not_ge
  by_cases hEight : e = 8
  · subst e
    exact profile_le_of_orderEight Q hP hclass ha.le (by linarith) hs₀ hs₁ hu
  by_cases he : 11 ≤ e ∧ e % 3 = 2
  · exact saturated_profile_le Q hP hclass ha (by linarith) hs₀ (by linarith) he.1 he.2
      (by linarith)
  · exact profile_le_of_tripled_widths Q hP hclass ha hs₀ hs₁ hb hsum hEight (by omega)

end Erdos361.Row21
