module

public import Erdos361.UpperBound.Rows.Row24.UpperPackingBranches
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The unit donor in the upper packing region at equality -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s B β : ℝ}

/-- Failure of all three caps fills more than the available mass in the anchor shell. -/
private theorem final_packing_anchor (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) (hd : D.step = 1) (hk : D.parameter = 1)
    (hs : 0 ≤ s) (hQ : B ≤ 1 / 9) (hroom : 1 / 9 - B < 4 / 9 - s)
    (heq : P s = B) (hanchor : P (4 / 9) ≤ 1 / 9)
    (hgap : P (s - 3 * a) + (B - β) ≤ D.top - a) (h9 : D.right 9 ≤ 1) :
    P (s - 3 * a) ≤ (s + (1 / 9 - B) - 4 * a - 2 * (B - β)) / 4 ∨
      P (s - 3 * a) ≤ (10 * a + 2 - 7 * (4 / 9 - (1 / 9 - B))) / 18 ∨
      P (s - 3 * a) ≤ (1 / 9 - B) / 4 := by
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := h
  let Q := 1 / 9 - B
  let lo := max s (D.left 4)
  let hi := min (4 / 9) (D.right 4)
  have hleft : D.left 4 + Q < 4 / 9 := by
    norm_num [UpperPackingDonor.left, hd, hk]
    norm_num [UpperPackingDonor.right, hd, hk] at h9
    dsimp [Q]
    linarith only [h₂, h9]
  have hright : s + Q < D.right 4 := by
    norm_num [UpperPackingDonor.right, hd, hk]
    dsimp [Q]
    linarith only [h₁, hgap]
  have hwidth : D.left 4 + Q < D.right 4 := by
    norm_num [UpperPackingDonor.right, UpperPackingDonor.left, hd, hk]
    dsimp [Q]
    linarith only [h₃]
  have hfit : lo + Q < hi := by
    dsimp [lo, hi]
    rcases max_choice s (D.left 4) with h | h <;> rw [h]
    · exact lt_min (by dsimp [Q]; linarith only [hroom]) hright
    · exact lt_min hleft hwidth
  let ε := (hi - lo - Q) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith only [hfit]
  have hlen : lo + ε + Q < hi - ε := by dsimp [ε]; linarith only [hfit]
  have hQ₀ : 0 ≤ Q := sub_nonneg.mpr hQ
  have hlo : s ≤ lo := le_max_left _ _
  have hhi : hi ≤ 4 / 9 := min_le_left _ _
  obtain ⟨A, Z, hA, hZ, hfill⟩ := D.blocks 4 (by rw [hk]; decide)
  have hfilled := A5.profile_add_le_of_fill hP.toIsProfile (d := D.step) D.step_pos
    (s := lo + ε) (t := hi - ε) (by linarith) (by linarith) hA hZ
    (show D.left 4 < lo + ε by have := le_max_right s (D.left 4); linarith)
    (show hi - ε < D.right 4 by have := min_le_right (4 / 9 : ℝ) (D.right 4); linarith) hfill
  rw [hd, Nat.cast_one, div_one] at hfilled
  have hp₁ := profile_monotone hP.toIsProfile (show s ≤ lo + ε by linarith)
  have hp₂ := profile_monotone hP.toIsProfile (show hi - ε ≤ 4 / 9 by linarith)
  dsimp [Q] at hlen
  linarith only [heq, hanchor, hp₁, hp₂, hfilled, hlen]

/-- Select the unit branch, retaining the support test when surplus is forbidden. -/
theorem final_packing_unit (D : UpperPackingDonor U S P a s)
    (R : UpperPackingReports U S P a s B β)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hd : D.step = 1) (hk : D.parameter = 1) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hr : B - a ≤ P (s - 3 * a)) (heq : P s = B)
    (hgap : P (s - 3 * a) + (B - β) ≤ D.top - a) (hg : β ≤ B)
    (h₉ : 9 * a + 2 * (s - 4 * a) < 1) (h₁₀ : 1 < 10 * B)
    (hQ : B ≤ 1 / 9) (hroom : 1 / 9 - B < 4 / 9 - s) (hanchor : P (4 / 9) ≤ 1 / 9)
    {unitSurplus : Bool} {stepTwoOK : Prop}
    (hsharp : unitSurplus = false → 10 * (1 - 9 * a - 2 * (B - a)) / 189 < B - a) :
    ∃ b ≤ D.top, UpperPackingBranch s a B β (P (s - 3 * a))
      (unitSurplus = true ∨ max R.d₁ R.d₂ = 0 ∧ R.upper = a) stepTwoOK b := by
  obtain ⟨B', hlow, hhigh⟩ := exists_between (show 1 / 10 < B by linarith)
  obtain ⟨h9, hu, hu', hb⟩ := D.unitOne hP h420 hd hk (B := B') hgap (sub_nonneg.mpr hg)
    (by linarith) h₉ (by linarith)
  refine ⟨_, hb, .unitOne ?_ hu hu'
    (final_packing_anchor D hP hd hk hs hQ hroom heq hanchor hgap h9)⟩
  by_cases h : unitSurplus = true
  · exact Or.inl h
  right
  -- The sharp gate allows a strictly smaller floor for both short support tests.
  let r := (10 - 90 * a) / 209
  have hp : r < P (s - 3 * a) := by
    dsimp [r]
    linarith only [hr, hsharp (Bool.eq_false_of_not_eq_true h)]
  have hgate : 10 * (1 - 9 * a - 2 * r) / 189 ≤ r := by dsimp [r]; linarith
  have h₁ := D.unitOne_triple_zero hP hd hk ha hp h9 hgate R.support₁
  have h₂ := D.unitOne_triple_zero hP hd hk ha hp h9 hgate R.support₂
  refine ⟨by rw [h₁, h₂, max_self], ?_⟩
  rcases R.supportUpper with h | ⟨e, j, he, hrank, h⟩
  · exact h
  · exact (D.unitOne_five_false hP hd hk ha hp h9 hgate he hrank h).elim

end Erdos361.Reciprocal
