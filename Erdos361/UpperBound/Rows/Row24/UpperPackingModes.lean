module

public import Erdos361.UpperBound.Rows.Row24.UpperPackingBranches
import Erdos361.UpperBound.Rows.Row24.Receiver
public import Erdos361.UpperBound.Rows.Row24.Triple
import Erdos361.UpperBound.Rows.Row24.UpperPackingPeriod
import Mathlib.Tactic.Linarith

/-! # Donor options for the Row 24 upper band -/

@[expose] public section

open Filter

namespace Erdos361.Row24

open Shared

/-- Optional gates for the early parity and restricted unit-one branches. -/
structure UpperPackingModeGates (s a B β : ℝ) (parity unitSurplus : Bool) : Prop where
  even : parity = true → (1 - 9 * a - 7 * (B - β)) / 18 ≤ B - a
  triple : parity = true → 5 * (s - 4 * a) / 27 ≤ B - a
  five : parity = true → 2 * (s - 4 * a) / 15 ≤ B - a
  shellLeft : parity = true → (1 + 4 * a - 16 * ((16 * B - 15 * a - 12 * packingTrim s a) / 13)) / 3 ≤ s
  shellRight : parity = true → 4 / 9 ≤ 4 * a + 8 * ((16 * B - 15 * a - 12 * packingTrim s a) / 13) + 2 * (B - β)
  unitWidth : unitSurplus = false → 10 * (1 - 9 * a - 2 * (B - a)) / 189 ≤ B - a

theorem UpperPackingBranch.mapOptions {s a B β u b : ℝ} {unit step unit' step' : Prop}
    (h : UpperPackingBranch s a B β u unit step b) (hu : unit → unit') (hs : step → step') :
    UpperPackingBranch s a B β u unit' step' b := by
  cases h with
  | wide h => exact .wide h
  | unitTwo h₁ h₂ => exact .unitTwo h₁ h₂
  | unitThreeLeft h₁ h₂ => exact .unitThreeLeft h₁ h₂
  | unitThreeRight h₁ h₂ => exact .unitThreeRight h₁ h₂
  | stepTwo v h₁ h₂ h₃ => exact .stepTwo (hs v) h₁ h₂ h₃
  | unitOne v h₁ h₂ h₃ => exact .unitOne (hu v) h₁ h₂ h₃

/-- The large-order five-slot comparison holds throughout the upper scale range. -/
theorem upperPacking_largeGate {s a : ℝ} (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (ha₀ : 99 / 1000 ≤ a) (hW : 0 ≤ s - 4 * a)
    (hfloor : (s - 4 * a) / 8 ≤ (5 * s - 1) / 11 - a) :
    3 * a * (s - 4 * a) / 32 ≤ ((5 * s - 1) / 11 - a) * (a - (s - 4 * a)) := by
  let W := s - 4 * a
  let r := (5 * s - 1) / 11 - a
  change 0 ≤ W at hW
  change W / 8 ≤ r at hfloor
  change 3 * a * W / 32 ≤ r * (a - W)
  have hW₂ : W ≤ a / 2 := by dsimp [W]; linarith
  have hpos : 0 ≤ a - W := by linarith
  by_cases hsmall : 4 * W ≤ a
  · have hlo := mul_le_mul_of_nonneg_right hfloor hpos
    have hhi := mul_le_mul_of_nonneg_right hsmall hW
    nlinarith only [hlo, hhi]
  · have hr : (15 * W - a) / 61 ≤ r := by dsimp [W, r]; linarith
    have hlo := mul_le_mul_of_nonneg_right hr hpos
    have hprod := mul_nonneg (show 0 ≤ W - a / 4 by linarith) (sub_nonneg.mpr hW₂)
    have hsq := mul_le_mul_of_nonneg_left hW₂ (show 0 ≤ a by linarith)
    nlinarith only [hlo, hprod, hsq]

/-- The selected options remove precisely the parity and restricted-unit surplus arms. -/
theorem profile_le_upperPacking_options {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : 2 / 21 ≤ a)
    (G : UpperPackingGates s a ((5 * s - 1) / 11) ((24 * s - 7) / 33))
    {parity unitSurplus : Bool}
    (O : UpperPackingModeGates s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) parity unitSurplus)
    {m : ℕ} (hm : 0 < m) (horder : W26OrderBound U S s a m)
    (h₃ : 3 * s - 3 * a ≤ 1 + a) (h₄ : 4 * s ≤ 1 + 8 * a)
    (hW26 : a + (max 0 (4 * s - 1 - 7 * a) / 2 + (s - 4 * a)) / m ≤ (5 * s - 1) / 11)
    (h₈ : 8 * a + (s - 4 * a) < 1) (h₉ : 9 * a + 2 * (s - 4 * a) < 1)
    (h₉₃ : 1 < 9 * a + 27 * ((5 * s - 1) / 11 - a))
    (h₁₀₂ : 1 < 10 * (a + 2 * ((5 * s - 1) / 11 - a))) (h₁₀ : 1 < 10 * ((5 * s - 1) / 11))
    (hscore : ∀ u b d f : ℝ, (5 * s - 1) / 11 - a < u →
      UpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) u
        (unitSurplus = true ∨ d = 0 ∧ f = a) (parity = false) b →
      UpperPackingDeficit s a u d → UpperPackingArm s a u ((24 * s - 7) / 33) ((5 * s - 1) / 11) f →
      13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b ≤ (5 * s - 1) / 11) :
    P s ≤ (5 * s - 1) / 11 := by
  have h420 := hclass.mono fun _ h => h.1
  have hhole (hex : (5 * s - 1) / 11 < P s) := eventually_notMem_hole_of_interval hP hs₀ hs₁
    (by linarith) hex (fun _ _ hy hβ hB => upperPacking_periodCap hP h420 hs₀ hs₁ ha₀ hex hy hβ hB)
  have hanchor := upperPacking_fourNinths hP hclass (by linarith) (by linarith [G.four])
  refine profile_le_upperPacking_with_reports hP h420 G
    (consecutiveTriple_W26_of_order_bound hP h420 G.positive G.four G.two h₃ h₄ hm horder hW26) hhole
    (branch := fun R b => UpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33)
      (P (s - 3 * a)) (unitSurplus = true ∨ R.d₁ = 0 ∧ R.d₂ = 0 ∧ R.upper = a)
      (parity = false) b) ?_ ?_
  · intro hex hu D R
    refine upperPacking_selectBranch D hP h420 (by linarith) G.least G.gap (by linarith)
      hu hex (hhole hex) h₈ h₉ h₉₃ h₁₀₂ h₁₀ (by linarith) (by linarith) hanchor ?_ ?_
    · intro hd hk hright
      by_cases hmode : unitSurplus = true
      · exact Or.inl hmode
      · right
        have hgate := O.unitWidth (Bool.eq_false_of_not_eq_true hmode)
        refine ⟨D.unitOne_triple_zero hP hd hk (by linarith) hu hright hgate R.support₁,
          D.unitOne_triple_zero hP hd hk (by linarith) hu hright hgate R.support₂, ?_⟩
        rcases R.supportUpper with h | ⟨e, j, he, hrank, h⟩
        · exact h
        · exact (D.unitOne_five_false hP hd hk (by linarith) hu hright hgate he hrank h).elim
    · intro hd hk hspan
      by_cases hmode : parity = true
      · exact (D.stepTwo_parity_false hP h420 hd hk (by linarith) (by linarith) hs₁ hex hanchor hu hspan
          (by linarith [G.four]) h₈ (O.even hmode) (O.triple hmode) (O.five hmode)
          (O.shellLeft hmode) (O.shellRight hmode) (by linarith) R.support₁ R.support₂ R.supportUpper
          R.unsaturated).elim
      · exact Bool.eq_false_of_not_eq_true hmode
  · intro R b hu hb
    exact ⟨hscore _ b R.d₁ R.upper hu
        (hb.mapOptions (fun h => h.imp_right fun h => ⟨h.1, h.2.2⟩) id) R.deficit₁ R.arm,
      hscore _ b R.d₂ R.upper hu
        (hb.mapOptions (fun h => h.imp_right fun h => h.2) id) R.deficit₂ R.arm⟩

end Erdos361.Row24
