module

public import Erdos361.UpperBound.Rows.Row26.Basic

import Erdos361.UpperBound.Rows.T5b.PureSix
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The pure-window caps of the G27 order-thirteen shell

The fourth window is bounded by the all-420 sixfold theorem or the moving sevenfold
theorem. The order-16 sevenfold cases can be checked using only the pure powers
through arity sixteen at the cutoff `11/36`. -/

@[expose] public section

open Filter

namespace Erdos361.G27

open Shared Certificates Certificates.T5bSevenfold

private def shellSeven : Spec :=
  ⟨4620, 4, 25, (NQ.ofFrac 107 2000), (NQ.ofFrac 59 1050),
    (NQ.ofFrac 11 36), (NQ.ofFrac 2611 18000), (NQ.ofFrac 33 598), []⟩

private def shellSevenCases : List (ℕ × ℕ × List ℕ × List A15Powers.Choice) := [
  (16, 8, [0, 1, 9], [⟨0, 0, 0⟩, ⟨2, 6, 8⟩, ⟨2, 3, 4⟩, ⟨2, 2, 0⟩,
    ⟨4, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩,
    ⟨2, 1, 0⟩, ⟨2, 6, 8⟩, ⟨2, 3, 4⟩, ⟨2, 2, 0⟩, ⟨4, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩]),
  (16, 8, [0, 1, 15], [⟨0, 0, 0⟩, ⟨2, 6, 8⟩, ⟨2, 3, 4⟩, ⟨2, 2, 0⟩,
    ⟨4, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩,
    ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨4, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 4⟩, ⟨2, 6, 8⟩]),
  (16, 8, [0, 3, 11], [⟨0, 0, 0⟩, ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨2, 6, 8⟩,
    ⟨4, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 3, 4⟩, ⟨3, 1, 0⟩,
    ⟨2, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨2, 6, 8⟩, ⟨4, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 3, 4⟩, ⟨3, 1, 0⟩]),
  (16, 8, [0, 3, 13], [⟨0, 0, 0⟩, ⟨3, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 6, 8⟩,
    ⟨4, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 3, 4⟩, ⟨2, 2, 0⟩,
    ⟨2, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 4⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨2, 6, 8⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩]),
  (16, 8, [0, 5, 11], [⟨0, 0, 0⟩, ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩,
    ⟨4, 1, 0⟩, ⟨2, 6, 8⟩, ⟨2, 3, 4⟩, ⟨3, 1, 0⟩,
    ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 3, 4⟩, ⟨2, 6, 8⟩, ⟨4, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩]),
  (16, 8, [0, 5, 13], [⟨0, 0, 0⟩, ⟨3, 1, 0⟩, ⟨2, 3, 4⟩, ⟨2, 1, 0⟩,
    ⟨4, 1, 0⟩, ⟨2, 6, 8⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩,
    ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 3, 4⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨2, 6, 8⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩]),
  (16, 8, [0, 7, 9], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 3, 4⟩, ⟨3, 1, 0⟩,
    ⟨4, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨2, 6, 8⟩,
    ⟨2, 1, 0⟩, ⟨2, 6, 8⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩, ⟨4, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 3, 4⟩, ⟨2, 1, 0⟩]),
  (16, 8, [0, 7, 15], [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩,
    ⟨4, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 4⟩, ⟨2, 6, 8⟩,
    ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨4, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 3, 4⟩, ⟨2, 6, 8⟩])]

private theorem shellSeven_ok : shellSeven.closed [9, 16] shellSevenCases = true := by
  decide +kernel

/-- The sixfold cap of the shorter order-thirteen shell. -/
theorem thirteen_sixfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : (4 * s - 1) / 5 ≤ a)
    (ha₁ : a ≤ 107 / 2000) (hex : Row26.bound s < P s) :
    windowMass P a (s - 3 * a) ≤ (2 / 11) * a := by
  have h420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    hclass.mono fun _ hn => ⟨(by norm_num : 420 ∣ 4620).trans hn.1, hn.2⟩
  have hmono := profile_monotone hP.toIsProfile (show s ≤ 43 / 140 by linarith)
  unfold Row26.bound at hex
  exact T5b.pureSixGate hP h420 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)

/-- The sevenfold cap of the longer order-thirteen shell. -/
theorem thirteen_sevenfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 107 / 2000 ≤ a)
    (ha₁ : a ≤ 59 / 1050) (hex : Row26.bound s < P s) :
    windowMass P a (s - 3 * a) ≤ (4 / 25) * a := by
  have hmono := profile_monotone hP.toIsProfile hs₁
  unfold Row26.bound at hex
  have h := T5b.sevenfoldGate shellSeven_ok hP hclass
    (by norm_num [shellSeven, NQ.val_ofFrac]; linarith)
    (by norm_num [shellSeven, NQ.val_ofFrac]; linarith)
    (by norm_num [shellSeven, NQ.val_ofFrac]; linarith)
    (by linarith : 0 ≤ s - 3 * a)
    (by norm_num [shellSeven, NQ.val_ofFrac]; linarith) (by linarith)
    (fun _ _ _ he => by simp [shellSeven] at he)
  norm_num [shellSeven] at h
  linarith

end Erdos361.G27
