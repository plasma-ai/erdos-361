module

public import Erdos361.UpperBound.Rows.Row24.SixfoldGates
import Erdos361.UpperBound.Rows.Row6.W33Donor
import Erdos361.UpperBound.Rows.Row6.W33Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Row 24: the window and light-donor bounds in the sixfold region

The two repeated-slot inequalities bound the short prefix from below.
With the light-tail cap, the short prefix through the selected donor
cutoff then has Lev type `(d, 1)`, including the possible projection loss.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Excess at the moving cutoff supplies the short-prefix mass floor and the top-window bound. -/
theorem sixfold_windows_of_excess (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 2468 / 5575)
    (ha₀ : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (ha₁ : a ≤ 17 / 133)
    (hex : (5 * s - 1) / 11 < P s) :
    sixfoldDonorFloor a s < P (s - 2 * a) ∧
      P s ≤ a / 2 + windowMass P a s / 2 + P (s - 2 * a) := by
  have hV := Row6.twoTop_le_of_gates hP h420 (s := s)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hU := Row6.topMid_le_of_gates hP h420 (s := s) (r := (5 * s - 1) / 11)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hV hex
    (by linarith) (fun h => ⟨by linarith, by linarith⟩)
  have hm : P s = windowMass P a s + windowMass P a (s - a) + P (s - 2 * a) := by
    rw [windowMass, windowMass, show s - a - a = s - 2 * a by ring]
    ring
  constructor
  · unfold sixfoldDonorFloor
    linarith only [hU, hV, hm, hex]
  · linarith only [hU, hm]

/-- A light-tail donor has Lev parameter one and step at most four. -/
theorem sixfold_light_donor (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) {q ε v : ℝ} (G : SixfoldDonorGates a s q ε v)
    (hfloor : sixfoldDonorFloor a s < P (s - 2 * a))
    (hlight : P (s - 2 * a) - P q ≤ sixfoldTailCap a s q v) :
    ∃ (y γ : ℕ → ℕ) (b : ℝ) (d : ℕ) (ρ : ZMod d), 1 ≤ d ∧ d ≤ 4 ∧ a ≤ b ∧ b ≤ q ∧
      d * P q ≤ b - a ∧ 3 * (b - a) + 3 * d * P q ≤ d * (a + 3 * ε) ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
      Tendsto (fun n => ((d * γ n : ℕ) : ℝ) / n) U (𝓝 (2 * (b - a) - 2 * d * P q)) ∧
      (∀ᶠ n in U, y n ∈ S n ∧ (leastPositive (S n) : ZMod d) = ρ) ∧
      ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ →
        h * leastPositive (S n) + d * γ n ≤ z → z + d * γ n ≤ h * y n → z ∈ S n := by
  have hp : sixfoldDonorFloor a s - sixfoldTailCap a s q v < P q := by
    linarith only [hfloor, hlight]
  exact Row6.sixfoldDonorWithLoss hP h420 ha G.cutoff_gt G.budget G.loss_nonneg G.loss
    (by linarith only [G.rank, hp]) (by linarith only [G.freiman, hp])
    (by linarith only [G.span, hp])

end Erdos361.Row24
