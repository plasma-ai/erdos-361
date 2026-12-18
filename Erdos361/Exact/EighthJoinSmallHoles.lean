module

public import Erdos361.Exact.EighthJoinData
import all Erdos361.Exact.SevenEndHighEquality
import all Erdos361.UpperBound.General.ForbiddenScales
import Erdos361.UpperBound.Rows.Row19.SplitWords
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three gaps below the second window at 23/60

At and above one eleventh, a prefix paired in three windows
leaves a large terminal shell. Reflecting this shell excludes
two intervals. Pairing at each actual period excludes a third.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- No period can lie strictly between one tenth and one ninth. -/
theorem eighth_join_small_period (D : EighthJoinData U S P a) (hl : 1 / 11 ≤ a)
    (hc : LongThirdCap U S P) {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y)
    (hY : 1 / 10 < Y) (hY' : Y < 1 / 9) : False := by
  let t := min (23 / 60) ((1 + 5 * Y) / 4)
  have ht : t ≤ 23 / 60 := min_le_left _ _
  have ht' : t ≤ (1 + 5 * Y) / 4 := min_le_right _ _
  have hp := pairedPrefix D.hP hy.pos.le (hc hy) (K := 3) (T := t)
    (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hp
  have h := profile_sub_le D.hP.toIsProfile ht
  rcases min_choice (23 / 60 : ℝ) ((1 + 5 * Y) / 4) with he | he <;>
    change t = _ at he <;> linarith only [D.hm, hY, hY', h, hp, he]

/-- Pairing at the periods in the first gap excludes every positive increment. -/
theorem eighth_join_small_gap (D : EighthJoinData U S P a) (hl : 1 / 11 ≤ a)
    (hc : LongThirdCap U S P) : P (1 / 9) ≤ P (1 / 10) := by
  by_contra! h
  obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP (by norm_num) (by norm_num) h
  exact eighth_join_small_period D hl hc hy hY hY'

/-- Two additional forbidden intervals come from shifting the shell
by twice a member or by the sum of a member and the minimum. -/
private theorem eighth_join_small_shell (D : EighthJoinData U S P a)
    (hl : 1 / 11 ≤ a) (hu : a < 1 / 10) (hc : LongThirdCap U S P)
    {L R : ℝ} (hL : L = 1 / 3 - a) (hR : R = 2 / 5 - 3 * a / 2) :
    P (R / 2) ≤ P (L / 2) ∧ P (R - a) ≤ P (L - a) := by
  let T := (1 + 5 * a) / 4
  have hT : T = (1 + 5 * a) / 4 := rfl
  have hx := leastPositive_actualPeriod D.hP (by linarith)
  have hp := pairedPrefix D.hP D.ha (hc hx) (K := 3) (T := T)
    (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hp
  have hs (u v : ℝ) (j k : ℕ) (hu₀ : 0 < u) (huv : u ≤ v)
      (hj : 0 < (j : ℝ)) (h₁ : L ≤ j * u + k * a) (h₂ : j * v + k * a ≤ R) :
      P v ≤ P u := by
    by_contra! h
    obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP hu₀ huv h
    have hsh := shell_signedTarget D.hP.toIsProfile D.hP.omits hy.mem hx.mem
      hy.tendsto hx.tendsto j k (show 0 ≤ T by linarith)
      (show T ≤ 23 / 60 by linarith)
    have hl' := h₁.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_left hY hj) _)
    have hu' := lt_of_lt_of_le (add_lt_add_left (mul_lt_mul_of_pos_left hY' hj) _) h₂
    rcases le_max_iff.mp hsh with h | h <;>
      linarith only [D.hm, hp, h, hl', hu', hT, hL, hR]
  constructor
  · apply hs _ _ 2 0 <;> norm_num <;> linarith
  · apply hs _ _ 1 1 <;> norm_num <;> linarith

/-- At most one third of the labels cannot supply the required mass
on the four intervals left between the gaps. -/
theorem eighth_join_small_labels (D : EighthJoinData U S P a)
    (hl : 1 / 11 ≤ a) (hu : a < 1 / 10) (hc : LongThirdCap U S P)
    (hp : 1 / 12 - 2 * a / 3 ≤ P (23 / 60 - 2 * a))
    {e : ℕ} {A : Finset (ZMod e)} (he : 0 < e) (hr : 3 * A.card ≤ e)
    {T : ℕ → ℕ} (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (23 / 60 - 2 * a)))
    (hA : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ A) : False := by
  let L := 1 / 3 - a
  let R := 2 / 5 - 3 * a / 2
  have hL : L = 1 / 3 - a := rfl
  have hR : R = 2 / 5 - 3 * a / 2 := rfl
  obtain ⟨hg₂, hg₃⟩ := eighth_join_small_shell D hl hu hc hL hR
  have hg₁ := eighth_join_small_gap D hl hc
  have hbound (u v : ℝ) (hu₀ : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 23 / 60 - 2 * a) :
      3 * (P v - P u) ≤ v - u := by
    have h := Row19.mul_profile_sub_le_of_labels D.hP.toIsProfile he hT hA hu₀ huv
    rw [min_eq_left hv, max_eq_right (sub_nonneg.mpr huv), max_eq_left (sub_nonpos.mpr hv)] at h
    have hr' : 3 * (A.card : ℝ) ≤ e := by exact_mod_cast hr
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr he : (0 : ℝ) < e)
    linarith only [h, mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr huv)]
  have h₁ := hbound a (1 / 10) D.ha hu.le (by linarith)
  have h₂ := hbound (1 / 9) (L / 2) (by norm_num) (by linarith) (by linarith)
  have h₃ := hbound (R / 2) (L - a) (by linarith) (by linarith) (by linarith)
  have h₄ := hbound (R - a) (23 / 60 - 2 * a) (by linarith) (by linarith) le_rfl
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
  linarith only [hl, hp, hL, hR, hz, hg₁, hg₂, hg₃, h₁, h₂, h₃, h₄]

end Erdos361.Reciprocal
