module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.Exact.FinalDonorUpperEarly
import Erdos361.Exact.FinalDonorUpperLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Excluding small donor mass from 5/48 through 16/147 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The terminal window estimate is strict above the last local cell. -/
private theorem final_upper_tail (rows : O2UpperRows P a)
    (hlo : 2099 / 19572 < a) (hhi : a ≤ 16 / 147) : P (37 / 84) < 3 / 28 := by
  generalize hs : (37 / 84 : ℝ) = s
  have hp := rows.donor (s - 3 * a) (by rw [hs])
  have h₁ := rows.pair (s - a) (s - 2 * a) (by linarith) (by linarith)
  have h₂ := rows.repeated 1 (s - 2 * a) s (by norm_num) (by linarith)
    (by linarith) (by linarith) (by norm_num; linarith) (by norm_num)
  have h₃ := rows.repeated 2 (s - a) s (by norm_num) (by linarith)
    (by linarith) (by linarith) (by norm_num; linarith) (by intro _; linarith)
  simp only [windowMass, repeatedSlotCost, Nat.cast_ofNat, Nat.cast_one] at h₁ h₂ h₃
  rw [max_eq_right (by linarith)] at h₁
  rw [max_eq_right (by linarith)] at h₂
  rw [max_eq_right (by linarith)] at h₃
  ring_nf at h₁ h₂ h₃ hp
  linarith

/-- At equality the first three windows cannot leave this little mass below them. -/
theorem final_donor_upper (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : P (37 / 84) = 3 / 28)
    (ha : 5 / 48 ≤ a) (ha' : a ≤ 16 / 147)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : False := by
  apply not_lt_of_ge hm.ge
  rcases le_or_gt a (3179 / 30000) with h | h
  · exact final_upper_early hP hclass ha h hm hp
  have rows := final_upper_rows hP hclass (by linarith) hm hp
  rcases le_or_gt a (2099 / 19572) with h' | h'
  · exact final_upper_local rows h.le h'
  exact final_upper_tail rows h' ha'

end Erdos361.Reciprocal
