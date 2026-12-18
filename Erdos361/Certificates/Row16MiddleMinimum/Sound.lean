module

public import Erdos361.Certificates.Row16MiddleMinimum.Data
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exhaustive exact affine comparison for middle minimum scales -/

@[expose] public section

namespace Erdos361.Certificates.Row16MiddleMinimum

private theorem max_choice (x y : ℝ) : max x y = x ∨ max x y = y := by
  rcases le_total y x with h | h
  · exact Or.inl (max_eq_left h)
  · exact Or.inr (max_eq_right h)

private theorem forbidden_choice {s a p m : ℝ}
    (hp : p ≤ max 0 (max (2 * (s - a - (2 * s - 1 / 6) / 7) / 3) ((8 * s - 2) / 5) - a) +
      max 0 (s - 2 * a - 2 * ((2 * s - 1 / 6) / 7))) :
    ∃ i : Fin 6, (forbiddenRows i).Holds ![s, a, p, m, 1] := by
  let R := (2 * s - 1 / 6) / 7
  let X := 2 * (s - a - R) / 3
  let Y := (8 * s - 2) / 5
  let Z := s - 2 * a - 2 * R
  change p ≤ max 0 (max X Y - a) + max 0 Z at hp
  have hleft : max 0 (max X Y - a) = 0 ∨
      max 0 (max X Y - a) = X - a ∨ max 0 (max X Y - a) = Y - a := by
    rcases max_choice 0 (max X Y - a) with h | h
    · exact Or.inl h
    rcases max_choice X Y with h' | h'
    · exact Or.inr (Or.inl (by rw [h, h']))
    · exact Or.inr (Or.inr (by rw [h, h']))
  rcases hleft with hL | hL | hL <;> rcases max_choice 0 Z with hR | hR <;>
    rw [hL, hR] at hp <;> try dsimp [X, Y, Z, R] at hp
  · refine ⟨0, ?_⟩
    norm_num [forbiddenRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
    linarith only [hp]
  · refine ⟨1, ?_⟩
    norm_num [forbiddenRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
    linarith only [hp]
  · refine ⟨2, ?_⟩
    norm_num [forbiddenRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
    linarith only [hp]
  · refine ⟨3, ?_⟩
    norm_num [forbiddenRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
    linarith only [hp]
  · refine ⟨4, ?_⟩
    norm_num [forbiddenRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
    linarith only [hp]
  · refine ⟨5, ?_⟩
    norm_num [forbiddenRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
    linarith only [hp]

/-- None of the 72 branches of the middle-minimum inequalities admits excess. -/
theorem no_middle_excess {s a p m : ℝ} (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : 17 / 200 ≤ a) (ha₁ : a ≤ 2 * ((2 * s - 1 / 6) / 7))
    (hex : (2 * s - 1 / 6) / 7 < m) (h3 : m ≤ 3 * a / 4)
    (hG : m ≤ p + 4 * a / 7 + max 0 (2 * s - 1 / 2 - 3 * a / 2))
    (hH : m ≤ p + a / 2 + max 0 (4 * s - 1 - 5 * a / 2))
    (hF : p ≤ max 0 (max (2 * (s - a - (2 * s - 1 / 6) / 7) / 3) ((8 * s - 2) / 5) - a) +
      max 0 (s - 2 * a - 2 * ((2 * s - 1 / 6) / 7)))
    (h7 : 1 + a < 7 * (s - 2 * a) ∨ p ≤ 2 * (s - 3 * a) / 9 ∨ p ≤ a / 7) : False := by
  let x : Fin 5 → ℝ := ![s, a, p, m, 1]
  have hbase (i : Fin 6) : (baseRows i).Holds x := by
    fin_cases i <;> norm_num [x, baseRows, Row.Holds, Row.eval, Fin.sum_univ_succ] <;>
      linarith only [hs₀, hs₁, ha₀, ha₁, h3, hex]
  obtain ⟨i, hi⟩ := forbidden_choice (m := m) hF
  have hgen : ∃ j : Fin 2, (genericRows j).Holds x := by
    rcases max_choice 0 (2 * s - 1 / 2 - 3 * a / 2) with h | h <;> rw [h] at hG
    · refine ⟨0, ?_⟩
      norm_num [x, genericRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
      linarith only [hG]
    · refine ⟨1, ?_⟩
      norm_num [x, genericRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
      linarith only [hG]
  have hhalf : ∃ k : Fin 2, (halfRows k).Holds x := by
    rcases max_choice 0 (4 * s - 1 - 5 * a / 2) with h | h <;> rw [h] at hH
    · refine ⟨0, ?_⟩
      norm_num [x, halfRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
      linarith only [hH]
    · refine ⟨1, ?_⟩
      norm_num [x, halfRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
      linarith only [hH]
  have hseven : ∃ l : Fin 3, (seventhRows l).Holds x := by
    rcases h7 with h | h | h
    · refine ⟨0, ?_⟩
      norm_num [x, seventhRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
      linarith only [h]
    · refine ⟨1, ?_⟩
      norm_num [x, seventhRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
      linarith only [h]
    · refine ⟨2, ?_⟩
      norm_num [x, seventhRows, Row.Holds, Row.eval, Fin.sum_univ_succ]
      linarith only [h]
  obtain ⟨j, hj⟩ := hgen
  obtain ⟨k, hk⟩ := hhalf
  obtain ⟨l, hl⟩ := hseven
  have hci := List.all_eq_true.mp witnesses_ok i (List.mem_finRange i)
  have hcj := List.all_eq_true.mp hci j (List.mem_finRange j)
  have hck := List.all_eq_true.mp hcj k (List.mem_finRange k)
  have hcl := List.all_eq_true.mp hck l (List.mem_finRange l)
  apply branchOK_sound (x := x) (by rfl) hcl
  intro n
  fin_cases n
  · exact hbase 0
  · exact hbase 1
  · exact hbase 2
  · exact hbase 3
  · exact hbase 4
  · exact hbase 5
  · exact hi
  · exact hj
  · exact hk
  · exact hl

end Erdos361.Certificates.Row16MiddleMinimum
