module

public import Erdos361.Exact.FourthTable
public import Erdos361.Exact.FourthTableOuter
import all Erdos361.Exact.MiddleCorrection

/-! # Both fixed real cutoffs throughout the open fourth band -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The exceptional progression for the order-seven count splits
according to divisibility by eleven and thirteen. -/
noncomputable def fourthCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if 420 ∣ n then
    let both (p : ℕ) (l b : ℝ) := (fourthTableLow p s l b M n, fourthTableHigh p s l b N n)
    if 11 ∣ n then
      if 13 ∣ n then both 9 (7 / 30) (7 / 30) else both 13 (41 / 180) (47 / 200)
    else both 11 (2 / 9) (19 / 80)
  else if 60 ∣ n then
    if s < 37 / 150 then (sevenCount M n + 3, n / 2 - N + sevenCount N n + 1)
    else (M - n / 5 + 2 + triangularInverse (n - 4 * M + 5), 3 * n / 10 + 1)
  else (outerValue s n, outerValue (1 - s) n)

private theorem fourth_class_eleven {n : ℕ} (hd : 420 ∣ n) (hp : ¬ 11 ∣ n) :
    FourthClass 11 (2 / 9) (19 / 80) n :=
  ⟨hd, Or.inl ⟨rfl, rfl, rfl, hp⟩⟩

private theorem fourth_class_thirteen {n : ℕ} (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n) :
    FourthClass 13 (41 / 180) (47 / 200) n :=
  ⟨by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl, hd, hp⟩)⟩

private theorem fourth_class_nine {n : ℕ} (hd : 4620 ∣ n) (hp : 13 ∣ n) :
    FourthClass 9 (7 / 30) (7 / 30) n :=
  ⟨by omega, Or.inr (Or.inr ⟨rfl, rfl, rfl,
    (show Nat.Coprime 4620 13 by decide).mul_dvd_of_dvd_of_dvd hd hp⟩)⟩

theorem fourth_complete {s : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4) :
    ∀ᶠ n in atTop, (maximumSizeReal s n, maximumSizeReal (1 - s) n) = fourthCounts s n := by
  filter_upwards [fourth_seven_real hl hu,
    fourth_table_real hl hu 11 (2 / 9) (19 / 80),
    fourth_table_real hl hu 13 (41 / 180) (47 / 200),
    fourth_table_real hl hu 9 (7 / 30) (7 / 30)] with n h₇ h₁₁ h₁₃ h₉
  by_cases hd : 420 ∣ n
  · simp only [fourthCounts, ite_eq_left hd]
    by_cases h : 11 ∣ n
    · have hd' : 4620 ∣ n := (show Nat.Coprime 420 11 by decide).mul_dvd_of_dvd_of_dvd hd h
      rw [ite_eq_left h]
      by_cases hp : 13 ∣ n
      · rw [ite_eq_left hp, Prod.mk.injEq]
        exact h₉ (fourth_class_nine hd' hp)
      · rw [ite_eq_right hp, Prod.mk.injEq]
        exact h₁₃ (fourth_class_thirteen hd' hp)
    · rw [ite_eq_right h, Prod.mk.injEq]
      exact h₁₁ (fourth_class_eleven hd h)
  · simpa only [fourthCounts, ite_eq_right hd] using h₇ (fun _ => hd)

theorem square_root_fourth_complete {s : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  have h₁₁ : SquareRootBound s (fun n => 4620 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 4620 ∣ n) := by
    refine middle_merge_both (square_root_fourth_table hl hu 13 (41 / 180) (47 / 200))
      (square_root_fourth_table hl hu 9 (7 / 30) (7 / 30)) ?_
    intro n hd
    by_cases hp : 13 ∣ n
    · exact Or.inr (fourth_class_nine hd hp)
    · exact Or.inl (fourth_class_thirteen hd hp)
  have h₇ : SquareRootBound s (fun n => 420 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 420 ∣ n) := by
    refine middle_merge_both (square_root_fourth_table hl hu 11 (2 / 9) (19 / 80)) h₁₁ ?_
    intro n hd
    by_cases hp : 11 ∣ n
    · exact Or.inr ((show Nat.Coprime 420 11 by decide).mul_dvd_of_dvd_of_dvd hd hp)
    · exact Or.inl (fourth_class_eleven hd hp)
  exact middle_merge_both h₇ (square_root_fourth_off hl hu) (fun n _ => em (420 ∣ n))

end Erdos361.Reciprocal
