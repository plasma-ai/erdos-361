module

public import Erdos361.Exact.QuarterBridgeTriple
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# Excluding density one third in the short prefix

The short prefix ends at c and its greatest term has scale b.
Cut the interval from a to c at its midpoint m. Two triples
force a flat profile between a + c and m + b. Translation
by b and doubling then leave too little room for the prefix.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

set_option maxHeartbeats 500000 in
theorem quarter_bridge_three {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s b : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n)
    (hhi : s < 4 / 9) (haE : a < (9 * s - 2) / 14)
    (hm : P s = s / 4)
    (hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a)
    (hU : (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ a)
    (hy : IsActualPeriod U S y b) (hbc : b ≤ s - 2 * a)
    (hPb : P b = P (s - 2 * a)) (hw : s - 3 * a = 3 * P (s - 2 * a))
    (hspan : 5 * (s - 3 * a) < 6 * (b - a))
    (has : 11 * s / 40 ≤ a) (h₆ : 2 * s + 2 * (b - a) ≤ 1) : False := by
  let c := s - 2 * a
  have hc : c = s - 2 * a := rfl
  have hp : c - a = 3 * P c := by unfold c; linarith
  have hz : 3 * a < 8 * windowMass P a s := by unfold windowMass; linarith
  let m := (a + c) / 2
  let t := (m + b) / 2
  have hma : m = (a + c) / 2 := rfl
  have ht : t = (m + b) / 2 := rfl
  have h₁ := quarter_bridge_triple (t := s) (v := m + b - a) (c := c) hP h210
    (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
    (by linarith) (by linarith) hp.le hz
  have h₂ := quarter_bridge_triple (t := m + b) (v := m + b) (c := c) hP h210
    (by linarith) (by linarith) (by linarith) le_rfl (by linarith)
    (by linarith) (by linarith) hp.le hz
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hzero' := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (m + b - a - a)
    (by linarith)
  have hg := growthLimit hP.toIsProfile hy (by decide : 1 ≤ 1) 1
    (bot := a + c - b) (top := m) (by linarith) (by linarith)
  have hg' := growthLimit hP.toIsProfile hy (by decide : 1 ≤ 2) 0
    (bot := m) (top := t) (by linarith) (by linarith)
  simp only [Nat.cast_one, one_mul, show a + c - b + b = s - a by linarith] at hg
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero,
    show 2 * m = s - a by linarith, show 2 * t = m + b by linarith] at hg'
  unfold windowMass at h₁ h₂
  linarith [profile_sub_le hP.toIsProfile (show t ≤ b by linarith),
    profile_sub_le hP.toIsProfile (show a ≤ a + c - b by linarith)]

end Erdos361.Reciprocal
