module

public import Erdos361.Exact.TenRoundLowerCost
import Mathlib.Tactic.IntervalCases

/-!
# Three-band and seven-band offset tables

Use u = floor(n/11) - 1 and v = n/10. List the largest label
first. For three bands the singleton 1 is also available.
-/

@[expose] public section

namespace Erdos361.Reciprocal.TenBands

def offsets : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => p.1 + p.2 + offsets ps

def weights : List (ℕ × ℕ) → ℕ
  | [] => 0
  | _ :: ps => ps.length + 1 + weights ps

def low : ℕ → List (ℕ × ℕ)
  | 0 => [(3, 0), (2, 0), (0, 0)]
  | 1 => [(3, 0), (2, 0), (1, 0)]
  | 2 => [(4, 0), (2, 0), (0, 0)]
  | 3 => [(4, 0), (2, 0), (1, 0)]
  | 4 => [(4, 0), (3, 0), (1, 0)]
  | 5 => [(4, 0), (3, 0), (1, 0)]
  | 6 => [(5, 0), (3, 0), (1, 0)]
  | 7 => [(5, 0), (3, 0), (1, 0)]
  | 8 => [(5, 0), (3, 0), (2, 0)]
  | 9 => [(5, 0), (4, 0), (1, 0)]
  | _ => [(5, 0), (4, 0), (2, 0)]

def high : ℕ → List (ℕ × ℕ)
  | 0 => [(7, 0), (6, 0), (6, 0), (5, 1), (4, 1), (2, 0), (1, 1)]
  | 1 => [(8, 0), (7, 0), (6, 0), (5, 1), (4, 1), (2, 0), (1, 1)]
  | 2 => [(9, 0), (8, 0), (6, 0), (5, 1), (4, 1), (3, 0), (1, 1)]
  | 3 => [(9, 0), (8, 0), (7, 0), (6, 1), (4, 1), (3, 0), (2, 1)]
  | 4 => [(10, 0), (9, 0), (7, 0), (6, 1), (4, 1), (3, 0), (2, 1)]
  | 5 => [(11, 0), (9, 0), (8, 0), (6, 1), (4, 1), (4, 0), (2, 1)]
  | 6 => [(11, 0), (10, 0), (8, 0), (7, 1), (5, 1), (3, 0), (2, 1)]
  | 7 => [(12, 0), (10, 0), (9, 0), (7, 1), (5, 1), (4, 0), (2, 1)]
  | 8 => [(13, 0), (11, 0), (9, 0), (7, 1), (5, 1), (4, 0), (2, 1)]
  | 9 => [(13, 0), (11, 0), (10, 0), (8, 1), (6, 1), (4, 0), (2, 1)]
  | _ => [(14, 0), (12, 0), (10, 0), (8, 1), (6, 1), (4, 0), (2, 1)]

/-- The two offsets never use more than four sites per unit label. -/
def small : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: ps => decide (p.1 + p.2 ≤ (ps.length + 1) * 4) && small ps

/-- At label total ten, even the largest band sum falls short. At
eleven, even the smallest exceeds the target. -/
def check (ps : List (ℕ × ℕ)) (r e : ℕ) : Bool :=
  small ps && !(fits Prod.fst ps 11 (2 * (r + 11))) && !(fits Prod.snd ps 10 (2 * e))

theorem low_check {r : ℕ} (hr : r < 11) :
    check (low r) r 1 = true ∧ (low r).length = 3 ∧ weights (low r) = 6 ∧
      270 + 30 * r ≤ 55 * offsets (low r) ∧ 55 * offsets (low r) < 325 + 30 * r := by
  interval_cases r <;> decide +kernel

theorem high_check {r : ℕ} (hr : r < 11) :
    check (high r) r 0 = true ∧ (high r).length = 7 ∧ weights (high r) = 28 ∧
      1840 + 140 * r ≤ 55 * offsets (high r) ∧ 55 * offsets (high r) < 1895 + 140 * r := by
  interval_cases r <;> decide +kernel

end Erdos361.Reciprocal.TenBands
