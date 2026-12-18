module

public import Erdos361.UpperBound.Rows.Row16.FrozenRankProfile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The finite uncontracted shifted half-pair rank integral -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row16

open Certificates.Row16G15Shifted (Cell orders cell_checks cells_cover)

/-- Every finite shifted order outside seven, nine and thirteen is controlled
by the eight frozen rank-integral rectangles. -/
theorem g15_shifted_finite_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (he₀ : 11 ≤ e) (he₁ : e < 43) (heodd : Odd e) (heno : ¬ e ∣ 60) (h₁₃ : e ≠ 13)
    (hs₀ : 256 / 825 ≤ s) (hs₁ : s ≤ 19 / 60) (ha₀ : 3 / 100 ≤ a) (ha₁ : a ≤ 17 / 200)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hcard : 2 * T.card + 1 = e)
    (hmiss : b ∉ T + T) (htail : ∀ c ∈ T, LabelTail U S e c (1 - 2 * s + 4 * a / 5)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  classical
  let ell := 2 * s - 4 * a / 5
  have he : 0 < e := by omega
  have horders : e ∈ orders := by
    obtain ⟨k, rfl⟩ := heodd
    have hk₀ : 5 ≤ k := by omega
    have hk₁ : k ≤ 20 := by omega
    interval_cases k <;> first | exact (heno (by decide)).elim | exact (h₁₃ rfl).elim | simp [orders]
  have hD : a < 2 * ell - 1 := by dsimp [ell]; linarith only [hs₀, ha₁]
  have hH : 0 ≤ 1 - ell := by dsimp [ell]; linarith only [hs₁, ha₀]
  have htail' (c : ZMod e) (hc : c ∈ T) : LabelTail U S e c (1 - ell) := by
    simpa only [show 1 - ell = 1 - 2 * s + 4 * a / 5 by dsimp [ell]; ring] using htail c hc
  obtain ⟨C, hC, hCs₀, hCs₁, hCa₀, hCa₁⟩ := cells_cover hs₀ hs₁ ha₀ ha₁
  obtain ⟨hgate, hscore⟩ := cell_checks hC horders
  have hbudget := (Cell.bounds hgate).2.1
  have hB : (C.budget.val : ℝ) ≤ ell := by rw [hbudget]; dsimp [ell]; linarith only [hCs₀, hCa₁]
  exact profile_le_frozen_rank_cell hP h60 he (by linarith only [hs₀]) hH hD
    hb hT₀ hcard hmiss htail' hCs₀ hCs₁ hCa₀ hB hgate hscore

end Erdos361.Row16
