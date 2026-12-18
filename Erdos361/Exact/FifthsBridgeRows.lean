module

public import Erdos361.UpperBound.Rows.Row23.HalfWord
public import Erdos361.UpperBound.Rows.Row22.WindowRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T5b.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public import Erdos361.Exact.FifthsBridgeHalf
import all Erdos361.UpperBound.Rows.Row23.WindowRows

/-! # Two choices of endpoint for the full-budget pairs -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row23

theorem fifths_bridge_unshifted {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (j : ℕ) (hj : 1 ≤ j)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : P s = (5 * s - 1) / 11)
    (hNo : ¬ LabelTail U S 11 0 (1 - 2 * s))
    (ha : 0 < a) (ha₁ : a ≤ 3 / 70) (hbot : 0 ≤ s - (j : ℝ) * a)
    (hbud : 2 * (2 * s - (j : ℝ) * a) ≤ 1 + a)
    (hshort : 2 * (s - (j : ℝ) * a) - a ≤ 1 - 2 * s) :
    P s ≤ (3 / 11 * ((j : ℝ) + 1) - (6 / 11 - 7 / 13)) * a + P (s - ((j : ℝ) + 1) * a) := by
  have hK : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
  have houter := fifths_bridge_half hP h420 hs₀ hs₁ hex hNo ha ha₁ (by linarith : 0 ≤ s) hbot
    (by linarith only [hbud]) (Or.inr rfl) (fun _ => Or.inr hshort)
  have hinner := reversedPrefix_le (P := P) (τ := s - a) (ρ := 6 / 11) (j - 1) ha.le
    (by rw [hK]; nlinarith only [hbot, ha]) (by
      intro u v hu hv _ _ hsum
      have h := fifths_bridge_half hP h420 hs₀ hs₁ hex hNo ha ha₁ hu hv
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
theorem fifths_bridge_staggered {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s τ shell : ℝ} (j : ℕ) (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : P s = (5 * s - 1) / 11)
    (hNo : ¬ LabelTail U S 11 0 (1 - 2 * s))
    (ha : 0 < a) (ha₁ : a ≤ 3 / 70) (hbot : 0 ≤ τ - (j : ℝ) * a)
    (hbud : 2 * (2 * τ - (j : ℝ) * a) ≤ 1 + a)
    (hshell : Row22.windowShell P s τ ≤ shell) :
    P s ≤ shell + (3 / 11 * ((j : ℝ) + 1)) * a + P (τ - ((j : ℝ) + 1) * a) := by
  have h := reversedPrefix_le (P := P) (τ := τ) (ρ := 6 / 11) (j + 1) ha.le (by push_cast; linarith) (by
    intro u v hu hv _ _ hsum
    have h := fifths_bridge_half hP h420 hs₀ hs₁ hex hNo ha ha₁ hu hv
      (by push_cast at hsum; linarith only [hbud, hsum]) (Or.inl rfl)
      (fun h => False.elim ((by decide : (11 : ℕ) ≠ 13) h))
    norm_num at h
    linarith only [h])
  have htop : P s ≤ Row22.windowShell P s τ + P τ := by
    simpa only [Row22.windowHeight_zero] using Row22.profile_le_windowShell_add (s := s) (τ := τ) hP
  push_cast at h
  nlinarith only [h, htop, hshell]

end Erdos361.Reciprocal
