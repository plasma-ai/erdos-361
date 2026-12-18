module

public import Erdos361.UpperBound.Rows.Row16.FloorTrimGeometry
public import Erdos361.UpperBound.Rows.Row16.FrozenRankProfile
import Erdos361.Certificates.Row16FloorRank.Sound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Finite saturated orders in the floor-rounded reverse pairs -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row16

open Certificates.Row16FloorRank (aKnot budget_val cell cell_checks cells_cover loss loss_val orders sKnot)

private theorem floor_cell_loss {i j : ℕ} {s a : ℝ}
    (hs : s ≤ (sKnot (i + 1)).val) (ha₀ : (aKnot j).val ≤ a) (ha₁ : a ≤ (aKnot (j + 1)).val) :
    floorTrimLoss s a ≤ (loss i j).val := by
  rw [loss_val]
  have haN : (0 : ℝ) ≤ (aKnot (j + 1)).val := by exact_mod_cast Certificates.NQ.val_nonneg _
  apply le_min
  · apply max_le (by linarith only [haN])
    exact (min_le_left _ _).trans (by linarith only [ha₁])
  · apply max_le (le_max_right _ _)
    refine (min_le_right _ _).trans (le_max_of_le_left ?_)
    linarith only [hs, ha₀, le_max_left (4 * ((sKnot (i + 1)).val : ℝ) - 1) 0]

/-- The checked floor rank integrals cover all odd finite orders from eleven
through forty-one that do not divide sixty. -/
theorem floor_saturated_finite_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (he₀ : 11 ≤ e) (he₁ : e < 43) (heodd : Odd e) (heno : ¬ e ∣ 60)
    (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825) (ha₁ : a ≤ 17 / 200)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC₀ : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s + floorTrimLoss s a)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  let δ := floorTrimLoss s a
  let ell := 2 * s - δ
  have hs : 0 ≤ s := by linarith only [hs₀]
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  have hδ₀ : 0 ≤ δ := le_max_left _ _
  have hδ₁ : δ ≤ a / 2 := max_le (by linarith only [ha]) (min_le_left _ _)
  have hH : 0 ≤ 1 - ell := by dsimp only [ell]; linarith only [hs₁, hδ₀]
  have hD : a < 2 * ell - 1 := by dsimp only [ell]; linarith only [hs₀, ha₁, hδ₁]
  have hord : e ∈ orders := by
    obtain ⟨k, rfl⟩ := heodd
    have hk₀ : 5 ≤ k := by omega
    have hk₁ : k ≤ 20 := by omega
    interval_cases k <;> first | exact (heno (by decide)).elim | simp [orders]
  obtain ⟨i, hi, j, hj, hsl, hsu, hal, hau⟩ := cells_cover hs₀ hs₁ ha ha₁
  obtain ⟨hgate, hscore⟩ := cell_checks hi hj hord
  have hB : (((cell i j).budget.val : ℝ)) ≤ ell := by
    rw [budget_val hgate]
    have h := floor_cell_loss hsu hal hau
    dsimp only [ell, δ]
    linarith only [hsl, h]
  have hTail : ∀ c ∈ C, LabelTail U S e c (1 - ell) := by
    simpa only [show 1 - ell = 1 - 2 * s + δ by dsimp only [ell]; ring] using htail
  exact profile_le_frozen_rank_cell hP h60 (by omega) hs hH hD hb hC₀ hcard hmiss hTail
    hsl hsu hal hB hgate hscore

end Erdos361.Row16
