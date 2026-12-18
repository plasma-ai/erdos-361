module

public import Erdos361.Exact.QuarterBridgeSingle
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Mathlib.Tactic.Linarith

/-!
# Strict reflection when the twofold interval has slack

Split the paired intervals at the centers for the two endpoint
reflections. The central pieces lose mass by the parity bound.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem quarter_bridge_mirror (hP : StandingProfile U S P a)
    {y : ℕ → ℕ} {b t u : ℝ} (hy : IsActualPeriod U S y b)
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1 - b) :
    P u - P t + (P (1 - b - t) - P (1 - b - u)) ≤ u - t := by
  have h := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 1) 1
    (bot := t) (top := u) (b := 1 - b - u) (t := 1 - b - t)
    ht htu (by linarith) (by linarith)
  simp only [Nat.cast_one, one_mul] at h
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h
  linarith

set_option maxHeartbeats 600000 in
theorem quarter_bridge_strict {b s p : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hev : ∀ᶠ n in U, 2 ∣ n) (ha : 0 < a)
    (hy : IsActualPeriod U S y b)
    (hf : QuarterBridgeFill U S (2 * b - 4 * p) (2 * a + 4 * p) 0)
    (hb : b = s - 2 * a) (ht : 2 * s + b ≥ 1)
    (hw : 2 * p ≤ b - a) (hw' : b - a < 4 * p) (hs' : 6 * a + 4 * (b - a) + 4 * p ≤ 1)
    (hg : P (1 / 2 - b + 2 * p) = P (1 / 2 - a - 2 * p))
    (hz : 2 * (P s - P (s - a)) = b - 4 * p) : b - a = 2 * p := by
  by_contra! hne
  have hgt := lt_of_le_of_ne hw (Ne.symm hne)
  obtain ⟨ε, he, he₁, he₂, he₃⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε < b - a - 2 * p ∧ ε < 1 / 2 - s - (b - a) ∧
        ε < (4 * p - (b - a)) / 2 := by
    obtain ⟨ε, he, he'⟩ := exists_between
      (lt_min (show 0 < b - a - 2 * p by linarith) (lt_min
        (show 0 < 1 / 2 - s - (b - a) by linarith)
        (show 0 < (4 * p - (b - a)) / 2 by linarith)))
    exact ⟨ε, he, by simpa only [lt_min_iff] using he'⟩
  have hc := quarter_bridge_cross hP hev ha hy hf he (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hx := leastPositive_actualPeriod hP ha
  have hxy : IsActualPeriod U S (fun n => leastPositive (S n) + y n) (a + b) := by
    refine ⟨?_, (hP.scale.add hy.tendsto).congr fun n => ?_, by linarith⟩
    · filter_upwards [hx.mem, hy.mem] with n hx' hy'
      exact (S n).add_mem hx' hy'
    · rw [Nat.cast_add, add_div]
  have h₁ := quarter_bridge_mirror (t := s - a) (u := 1 / 2 - b - ε) hP hxy
    (by linarith) (by linarith) (by linarith)
  have h₂ := quarter_bridge_mirror (t := 1 / 2 - b + ε) (u := 1 / 2 - a - 2 * p) hP hxy
    (by linarith) (by linarith) (by linarith)
  have h₃ := T3.profile_sub_le_of_reflect_mem (α := 1 - b - s) (β := s)
    hP hy.mem hy.tendsto (by linarith) (by linarith) (by ring)
  rw [show 1 - (a + b) - (s - a) = 1 - b - s by ring,
    show 1 - (a + b) - (1 / 2 - b - ε) = 1 / 2 - a + ε by ring] at h₁
  rw [show 1 - (a + b) - (1 / 2 - b + ε) = 1 / 2 - a - ε by ring,
    show 1 - (a + b) - (1 / 2 - a - 2 * p) = 1 / 2 - b + 2 * p by ring] at h₂
  linarith

end Erdos361.Reciprocal
