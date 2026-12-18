module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The soft donor floor on the left part of O2

For a positive donor of difference step below `8`, the triple below `37/84` can have excess only
when the limiting purity height falls inside the donor. The excess costs at most one eighth of
that gap, whether or not the triple at the least period is saturated. -/

@[expose] public section

namespace Erdos361.Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The soft donor floor through `2/21`, for a positive donor with difference step below `8`. -/
theorem o2_profile_le_soft_donor (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21) {b : ℝ} (hab : a ≤ b)
    (hb : b ≤ 37 / 84 - 3 * a) (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c) :
    P (37 / 84) ≤ P (37 / 84 - 3 * a) + a + max 0 ((b - a - (1 + 4 * a - 3 * (37 / 84))) / 8) := by
  have ha : 0 < a := by linarith
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hx := leastPositive_actualPeriod hP ha
  by_contra! h
  set D := b - a - (1 + 4 * a - 3 * (37 / 84)) with hD
  set δ := P (37 / 84) - (P (37 / 84 - 3 * a) + a + max 0 (D / 8)) with hδ
  have hδ₀ : 0 < δ := by rw [hδ]; linarith [h]
  set ε := min ((1 - b) / 2) δ with hε
  have hε₀ : 0 < ε := lt_min (by linarith) hδ₀
  have hε₁ : ε ≤ (1 - b) / 2 := min_le_left _ _
  have hε₂ : ε ≤ δ := min_le_right _ _
  have ht := o1_purity_of_budget hP h420 hx ha (c := b + ε) (by linarith) (by linarith)
    (hstep _ (by linarith)) (u := 37 / 84) (v := 37 / 84 - a) (w := 37 / 84 - 2 * a)
    (by norm_num) (by linarith) (by linarith) (by linarith)
  have h₁ : max 0 ((37 / 84 + (37 / 84 - a) + (37 / 84 - 2 * a) - 1 - 2 * a + (b + ε)) / 8) ≤
      max 0 (D / 8) + ε / 8 := by
    rw [show (37 / 84 + (37 / 84 - a) + (37 / 84 - 2 * a) - 1 - 2 * a + (b + ε)) / 8 =
      D / 8 + ε / 8 by rw [hD]; ring]
    apply max_le (by linarith [le_max_left 0 (D / 8)])
    linarith [le_max_right 0 (D / 8)]
  simp only [windowMass] at ht
  rw [show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring,
    show (37 / 84 : ℝ) - 2 * a - a = 37 / 84 - 3 * a by ring] at ht
  linarith

/-- A donor of small difference step and Lev product at least `8` cannot give excess on the
left O2 band. -/
theorem profile_le_o2_left_of_large_product (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    {b : ℝ} (hab : a ≤ b) (hb : b ≤ 37 / 84 - 3 * a) (hstep : ∀ c : ℝ, b < c → O1SmallStep U S c)
    (hcap : 8 * P (37 / 84 - 3 * a) ≤ 37 / 84 - 4 * a) : P (37 / 84) ≤ 3 / 28 := by
  have h := o2_profile_le_soft_donor hP hclass ha₁ ha₂ hab hb hstep
  have hmax : max 0 ((b - a - (1 + 4 * a - 3 * (37 / 84))) / 8) ≤
      (4 * (37 / 84) - 8 * a - 1) / 8 := max_le (by linarith) (by linarith)
  linarith

end Erdos361.Row6
