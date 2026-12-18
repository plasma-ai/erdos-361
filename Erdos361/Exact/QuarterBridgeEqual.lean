module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.W33
import Erdos361.UpperBound.Rows.Row6.W33Donor
import Erdos361.UpperBound.Rows.Row6.W33Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A full first interval at three sevenths

When the bottom of the reflection gap falls below five fourteenths,
two additional reflections suffice. The periods are the sum of
the prefix endpoints and twice the upper endpoint.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem quarter_bridge_reflect (hP : StandingProfile U S P a)
    {y : ℕ → ℕ} {b t u : ℝ} (hy : IsActualPeriod U S y b)
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1 - b) :
    P u - P t + (P (1 - b - t) - P (1 - b - u)) ≤ u - t := by
  have h := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 1) 1
    (bot := t) (top := u) (b := 1 - b - u) (t := 1 - b - t)
    ht htu (by linarith) (by linarith)
  simp only [Nat.cast_one, one_mul] at h
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h
  linarith

set_option maxHeartbeats 700000 in
theorem quarter_bridge_equal (hP : StandingProfile U S P a)
    {y : ℕ → ℕ} (hy : IsActualPeriod U S y (1 / 7))
    (ha : 11 * (3 / 7) / 40 ≤ a) (ha' : a < (9 * (3 / 7) - 2) / 14)
    (hm : P (3 / 7) = 3 / 28) (hp : P (1 / 7) = 1 / 7 - a)
    (hV : 2 * (P (3 / 7) - P (3 / 7 - a)) + P (3 / 7 - 2 * a) ≤ a)
    (hU : P (3 / 7) - P (3 / 7 - a) + 2 * (P (3 / 7 - a) - P (3 / 7 - 2 * a)) ≤ a) :
    P (1 / 7) - P (1 / 8) = 1 / 7 - 1 / 8 := by
  have hx := leastPositive_actualPeriod hP (by linarith)
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ le_rfl
  have hmono := profile_monotone hP.toIsProfile
  have h₇ := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 7) 0
    (bot := a) (top := 1 / 7) (b := a) (t := 1 / 7)
    (by linarith) (by linarith) (by linarith) (by linarith)
  norm_num at h₇
  have ha₀ : 1 / 8 ≤ a := by
    simp only [max_def] at h₇
    split_ifs at h₇ <;> linarith
  have hgap (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 7) :
      P (1 - k * a) ≤ P (1 - k * (1 / 7)) := by
    have hle : (k : ℝ) ≤ 7 := by exact_mod_cast hk'
    have hr := reflectRow hP.toIsProfile hP.omits hx hk 0
      (bot := a) (top := 1 / 7) (b := 1 - k * (1 / 7)) (t := 1 - k * a)
      (by linarith) (by linarith) (by linarith) (by
        linarith only [mul_le_mul_of_nonneg_left (show a ≤ 1 / 7 by linarith)
          (Nat.cast_nonneg (α := ℝ) k)])
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_self, max_self] at hr
    rw [max_eq_left (by linarith)] at hr
    rw [hp, hz] at hr
    linarith only [hr]
  have h₂ := hgap 2 (by decide) (by decide)
  have h₅ := hgap 5 (by decide) (by decide)
  have h₆ := hgap 6 (by decide) (by decide)
  have hg := growthLimit hP.toIsProfile hx (by decide : 1 ≤ 2) 0
    (bot := 5 / 14) (top := 1 / 2 - a) (by norm_num) (by linarith)
  norm_num at h₂ h₅ h₆ hg
  rw [show 2 * (1 / 2 - a) = 1 - 2 * a by ring] at hg
  have hshort : P (3 / 7 - 2 * a) = 1 / 7 - a := by
    linarith [hmono (show 1 / 7 ≤ 3 / 7 - 2 * a by linarith),
      hmono (show 3 / 7 - 2 * a ≤ 1 - 6 * a by linarith)]
  have hgap' : P (5 / 14) ≤ P (1 - 5 * a) := by
    rcases le_or_gt (5 / 14) (1 - 5 * a) with h | h
    · exact hmono h
    have hxx : IsActualPeriod U S (fun n => leastPositive (S n) + leastPositive (S n))
        (a + a) := by
      refine ⟨hx.mem.mono fun n hn => (S n).add_mem hn hn,
        (hx.tendsto.add hx.tendsto).congr fun n => ?_, by linarith⟩
      rw [Nat.cast_add, add_div]
    have hxy : IsActualPeriod U S (fun n => leastPositive (S n) + y n) (a + 1 / 7) := by
      refine ⟨?_, (hx.tendsto.add hy.tendsto).congr fun n => ?_, by linarith⟩
      · filter_upwards [hx.mem, hy.mem] with n hx' hy'
        exact (S n).add_mem hx' hy'
      · rw [Nat.cast_add, add_div]
    have hyy : IsActualPeriod U S (fun n => y n + y n) (1 / 7 + 1 / 7) := by
      refine ⟨hy.mem.mono fun n hn => (S n).add_mem hn hn,
        (hy.tendsto.add hy.tendsto).congr fun n => ?_, by norm_num⟩
      rw [Nat.cast_add, add_div]
    let t := 1 / 2 - a
    let r := 1 / 7 - a
    have ht : t = 1 / 2 - a := rfl
    have hr : r = 1 / 7 - a := rfl
    have hx' := quarter_bridge_reflect hP hxx (by linarith) h.le (by linarith)
    rw [show 1 - (a + a) - (1 - 5 * a) = 3 * a by ring,
      show 1 - (a + a) - 5 / 14 = t + r by linarith] at hx'
    have hfull : r ≤ P (t + r) - P t := by
      rw [ht]
      linarith [hmono (show 2 / 7 ≤ 3 / 7 - a by linarith),
        profile_sub_le hP.toIsProfile (show 3 * a ≤ 3 / 7 by linarith)]
    have hm₁ := quarter_bridge_reflect hP hxy (t := t) (u := t + r)
      (by linarith) (by linarith) (by linarith)
    have hm₂ := quarter_bridge_reflect hP hyy (t := t) (u := t + r)
      (by linarith) (by linarith) (by linarith)
    rw [show 1 - (a + 1 / 7) - t = 5 / 14 by linarith,
      show 1 - (a + 1 / 7) - (t + r) = 1 - (1 / 7 + 1 / 7) - t by linarith] at hm₁
    linarith [hmono (show 1 - (1 / 7 + 1 / 7) - (t + r) ≤ 1 - 5 * a by linarith)]
  have hlast : a - 1 / 14 ≤ P (3 / 7) - P (1 / 2 - a) := by
    linarith [hmono (show 2 / 7 ≤ 3 / 7 - a by linarith)]
  have hr := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 2) 0
    (bot := 1 / 2 - a) (top := 3 / 7) (b := 1 / 7) (t := 2 * a)
    (by linarith) (by linarith) (by norm_num) (by linarith)
  norm_num at hr
  rw [max_eq_left (by linarith)] at hr
  have he : a = 1 / 8 := by
    linarith [profile_sub_le hP.toIsProfile (show 2 * a ≤ 2 / 7 by linarith),
      hmono (show 3 / 7 - a ≤ 1 - 5 * a by linarith)]
  rw [he] at hp hz
  linarith

end Erdos361.Reciprocal
