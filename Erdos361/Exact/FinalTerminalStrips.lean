module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# A full first interval at the terminal cutoff

When the first interval is full, the reflected fivefold and sixfold sums
leave two gaps. The strips at one quarter and three eighths bound the
mass remaining above the first interval.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The full first interval leaves too little mass through three sevenths. -/
theorem final_terminal_strips (hP : StandingProfile U S P a)
    (ha₁ : 1 / 8 < a) (ha₂ : a ≤ 11 / 84) (hp : P (1 / 7) = 1 / 7 - a) :
    P (3 / 7) < 3 / 28 := by
  have ha₀ : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha₀
  have hPa := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hG₆ := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 6) 0
    (bot := a) (top := 1 / 7) (b := 1 / 7) (t := 1 - 6 * a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hG₅ := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 5) 0
    (bot := a) (top := 1 / 7) (b := 2 / 7) (t := 1 - 5 * a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  push_cast at hG₆ hG₅
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at hG₆ hG₅
  set R₂ := 6 * (a - 1 / 8) with hR₂def
  set R₃ := 5 * (a - 1 / 8) with hR₃def
  have hR₂ : 0 ≤ R₂ := by linarith
  have hR₃ : 0 ≤ R₃ := by linarith
  have hR₂₃ : R₂ ≤ 2 * R₃ := by linarith
  have h2a : |2 * a - 1 / 4| ≤ R₂ := abs_le.mpr ⟨by linarith, by linarith⟩
  have h3a : |3 * a - 3 / 8| ≤ R₃ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hx (k : ℕ) : (∀ᶠ n in U, k * leastPositive (S n) ∈ S n) ∧
      Tendsto (fun n => ((k * leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (k * a)) := by
    refine ⟨hy.mem.mono fun n hn => ?_, (hP.scale.const_mul (k : ℝ)).congr
      fun n => by push_cast; ring⟩
    simpa using (S n).nsmul_mem hn k
  have hS₂ := strip_le_of_copies hP (k := 4) (c := 1 / 4) (by norm_num) (by norm_num) hR₂
    (hx 2).1 (hx 2).2 (by push_cast; linarith only [(abs_le.mp h2a).1])
    (by push_cast; linarith only [(abs_le.mp h2a).2])
  have hS₃ : (P (1 / 4 + R₂) - P (1 / 4 - R₂)) + 2 * (P (3 / 8 + R₃) - P (3 / 8 - R₃)) ≤
      R₂ + 2 * R₃ := by
    have h := reciprocalStrips U S P a 3 ![1 / 4, 3 / 8, 3 / 8] ![R₂, R₃, R₃] hP (by norm_num)
      (by simp only [Fin.sum_univ_three]; norm_num)
      (fun i => by fin_cases i <;> simpa)
      (fun i => by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        fin_cases i <;> simp <;> linarith only [hR₂, hR₃, hR₂₃])
      (fun i => by
        fin_cases i
        · exact ⟨_, _, (hx 2).1, (hx 2).2, by push_cast; linarith only [(abs_le.mp h2a).1],
            by push_cast; linarith only [(abs_le.mp h2a).2]⟩
        all_goals exact ⟨_, _, (hx 3).1, (hx 3).2,
          by push_cast; linarith only [(abs_le.mp h3a).1],
          by push_cast; linarith only [(abs_le.mp h3a).2]⟩)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    linarith only [h]
  rw [show 1 - 6 * a = 1 / 4 - R₂ by linarith] at hG₆
  rw [show 1 - 5 * a = 3 / 8 - R₃ by linarith] at hG₅
  have h₂ := profile_sub_le hP.toIsProfile (show 1 / 4 + R₂ ≤ 2 / 7 by linarith)
  have h₃ := profile_sub_le hP.toIsProfile (show 3 / 8 + R₃ ≤ 3 / 7 by linarith)
  linarith

end Erdos361.Reciprocal
