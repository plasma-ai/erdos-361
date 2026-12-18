module

public import Erdos361.UpperBound.Rows.Row23.HalfWord
public import Erdos361.UpperBound.Rows.Row22.WindowRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T5b.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Unshifted and staggered windows on the Row 23 ramp -/

@[expose] public section

open Filter
open scoped BigOperators

namespace Erdos361.Row23

open Shared

/-- The truncated half-period cap at the actual least period on the moving ramp. -/
def TruncatedRampCap : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s u v : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) →
    21 / 50 ≤ s → s ≤ 71 / 168 → (5 * s - 1) / 11 < P s → 17 / 2000 ≤ a → a ≤ 3 / 70 →
    0 ≤ u → 0 ≤ v → u ≤ s + a → v ≤ s + a →
    2 * (u + v) ≤ 1 + a → u + v - 3 * a / 2 ≤ 23 / 50 →
    windowMass P a u + windowMass P a v ≤ a / 2

private theorem reversedPrefix_le {P : ℝ → ℝ} {a τ ρ : ℝ} (K : ℕ) (ha : 0 ≤ a)
    (hbot : ((K : ℝ) - 1) * a ≤ τ)
    (hcap : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ≤ τ → v ≤ τ → u + v = 2 * τ - ((K : ℝ) - 1) * a →
      windowMass P a u + windowMass P a v ≤ ρ * a) :
    P τ - P (τ - (K : ℝ) * a) ≤ (K : ℝ) * (ρ * a) / 2 := by
  have hpair := T5b.reversePairs_of_gate (K := K) (Q := fun w => w = 2 * τ - ((K : ℝ) - 1) * a)
    ha hbot rfl hcap
  have hsum := Finset.sum_le_sum fun i hi => hpair i (Finset.mem_range.mp hi)
  have hrev := Finset.sum_range_reflect (fun i : ℕ => windowMass P a (τ - (i : ℝ) * a)) K
  rw [Finset.sum_add_distrib, hrev, sum_windowMass_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith only [hsum]

/-- **Unshifted windows.** The outer pair uses the short-slot bound, while the inner
windows pair at the ordinary budget. -/
theorem profile_le_unshiftedFive {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (j : ℕ) (hj : 1 ≤ j)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : (5 * s - 1) / 11 < P s)
    (ha : 0 < a) (ha₁ : a ≤ 3 / 70) (hbot : 0 ≤ s - (j : ℝ) * a)
    (hbud : 2 * (2 * s - (j : ℝ) * a) ≤ 1 + a)
    (hshort : 2 * (s - (j : ℝ) * a) - a ≤ 1 - 2 * s) :
    P s ≤ (3 / 11 * ((j : ℝ) + 1) - (6 / 11 - 7 / 13)) * a + P (s - ((j : ℝ) + 1) * a) := by
  have hK : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  have houter := halfWord_le hP h420 hs₀ hs₁ hex ha ha₁ (by linarith : 0 ≤ s) hbot
    (by linarith only [hbud]) (Or.inr rfl) (fun _ => Or.inr hshort)
  have hinner := reversedPrefix_le (P := P) (τ := s - a) (ρ := 6 / 11) (j - 1) ha.le
    (by rw [hK]; nlinarith only [hbot, ha]) (by
      intro u v hu hv _ _ hsum
      have h := halfWord_le hP h420 hs₀ hs₁ hex ha ha₁ hu hv
        (by rw [hsum, hK]; nlinarith only [hbud]) (Or.inl rfl)
        (fun h => False.elim ((by decide : (11 : ℕ) ≠ 13) h))
      norm_num at h
      linarith only [h])
  rw [hK] at hinner
  rw [show s - a - ((j : ℝ) - 1) * a = s - (j : ℝ) * a by ring] at hinner
  unfold windowMass at houter
  rw [show s - (j : ℝ) * a - a = s - ((j : ℝ) + 1) * a by ring] at houter
  norm_num at houter
  nlinarith only [hinner, houter]

/-- **Staggered windows.** The shell has its own bound and all reversed pairs
use the ordinary budget. -/
theorem profile_le_staggeredFive {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s τ shell : ℝ} (j : ℕ) (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : (5 * s - 1) / 11 < P s)
    (ha : 0 < a) (ha₁ : a ≤ 3 / 70) (hbot : 0 ≤ τ - (j : ℝ) * a)
    (hbud : 2 * (2 * τ - (j : ℝ) * a) ≤ 1 + a)
    (hshell : Row22.windowShell P s τ ≤ shell) :
    P s ≤ shell + (3 / 11 * ((j : ℝ) + 1)) * a + P (τ - ((j : ℝ) + 1) * a) := by
  have h := reversedPrefix_le (P := P) (τ := τ) (ρ := 6 / 11) (j + 1) ha.le (by push_cast; linarith) (by
    intro u v hu hv _ _ hsum
    have h := halfWord_le hP h420 hs₀ hs₁ hex ha ha₁ hu hv
      (by push_cast at hsum; linarith only [hbud, hsum]) (Or.inl rfl)
      (fun h => False.elim ((by decide : (11 : ℕ) ≠ 13) h))
    norm_num at h
    linarith only [h])
  have htop : P s ≤ Row22.windowShell P s τ + P τ := by
    simpa only [Row22.windowHeight_zero] using Row22.profile_le_windowShell_add (s := s) (τ := τ) hP
  push_cast at h
  nlinarith only [h, htop, hshell]

/-- **Truncated pairs.** A shell and all reversed pairs fit under the truncated cap. Setting the
offset equal to the cutoff gives the unshifted version with a zero shell. -/
theorem profile_le_windowsSeven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s τ shell : ℝ} (cap : TruncatedRampCap) (j : ℕ)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : (5 * s - 1) / 11 < P s)
    (ha₀ : 17 / 2000 ≤ a) (ha₁ : a ≤ 3 / 70) (hbot : 0 ≤ τ - (j : ℝ) * a)
    (htop : τ ≤ s + a) (hbud : 2 * (2 * τ - (j : ℝ) * a) ≤ 1 + a)
    (htail : 2 * τ - (j : ℝ) * a - 3 * a / 2 ≤ 23 / 50)
    (hshell : Row22.windowShell P s τ ≤ shell) :
    P s ≤ shell + (1 / 4 * ((j : ℝ) + 1)) * a + P (τ - ((j : ℝ) + 1) * a) := by
  have ha : 0 ≤ a := by linarith only [ha₀]
  have h := reversedPrefix_le (P := P) (τ := τ) (ρ := 1 / 2) (j + 1) ha (by push_cast; linarith) (by
    intro u v hu hv huτ hvτ hsum
    push_cast at hsum
    have h := cap hP hclass hs₀ hs₁ hex ha₀ ha₁ hu hv (huτ.trans htop) (hvτ.trans htop)
      (by linarith only [hsum, hbud]) (by linarith only [hsum, htail])
    linarith only [h])
  have hs : P s ≤ Row22.windowShell P s τ + P τ := by
    simpa only [Row22.windowHeight_zero] using Row22.profile_le_windowShell_add (s := s) (τ := τ) hP
  push_cast at h
  nlinarith only [h, hs, hshell]

end Erdos361.Row23
