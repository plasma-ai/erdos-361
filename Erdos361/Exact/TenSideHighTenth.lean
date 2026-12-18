module

public import Erdos361.Exact.TenSideHighData
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding the minimum one tenth at the end of the order-ten plateau -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

/-- In units of 1/220 the first band from 22 to 23 is full.
Thus h copies fill the interior from 22h to 23h, leaving no
members whose k-fold multiple reflects into that interval. -/
private theorem ten_side_high_tenth_gap (D : TenSideHighData U S P (1 / 10))
    (hp : P (23 / 220) = 1 / 220) (h k : ℕ) (hh : 2 ≤ h) (hk : 0 < k)
    (l u : ℝ) (hl : 220 - 23 * (h : ℝ) ≤ k * l) (hu : k * u ≤ 220 - 22 * (h : ℝ)) :
    P (u / 220) ≤ P (l / 220) := by
  have hpos : 0 < P (23 / 220) := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hb, _, hw, _, _, _, hfill⟩ :=
    T3.prefixLevBlock D.hP (by norm_num) hpos
  have hdj : d * j ≤ 1 := by
    by_contra! h
    have hprod : (2 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hpos.le]
  have hd' := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj' := (Nat.le_mul_of_pos_left j hd).trans hdj
  obtain ⟨rfl, rfl⟩ : d = 1 ∧ j = 1 := ⟨by omega, by omega⟩
  norm_num at hw
  have he : b = 23 / 220 := by linarith
  have hf := hfill h hh
  rw [he, hp] at hf
  have hunit := fun L R hL hR => (hf L R hL hR).mono fun _ hn z => hn z (Subsingleton.elim _ _)
  exact Row4.profile_le_of_unitBlock D.hP hunit hk (by push_cast; linarith)
    (by push_cast; linarith) (by linarith [Nat.cast_nonneg (α := ℝ) h])

/-- Seven reflected gaps leave at most 16/3 units below the
middle window. An eighth gap leaves just one unit above it.
The pair bound on the window gives a total strictly below 12. -/
theorem ten_side_high_tenth {a : ℝ} (D : TenSideHighData U S P a)
    (ha : a = 1 / 10) (hp : P (67 / 220 - 2 * a) = 1 / 220) : False := by
  subst a
  rw [show (67 : ℝ) / 220 - 2 * (1 / 10) = 23 / 220 by norm_num] at hp
  have gap := ten_side_high_tenth_gap D hp
  have h₁ := gap 3 6 (by decide) (by decide) (151 / 6) (77 / 3) (by norm_num) (by norm_num)
  have h₂ := gap 4 5 (by decide) (by decide) (77 / 3) (132 / 5) (by norm_num) (by norm_num)
  have h₃ := gap 5 4 (by decide) (by decide) (132 / 5) (55 / 2) (by norm_num) (by norm_num)
  have h₄ := gap 6 3 (by decide) (by decide) (55 / 2) (88 / 3) (by norm_num) (by norm_num)
  have h₅ := gap 7 2 (by decide) (by decide) (59 / 2) 33 (by norm_num) (by norm_num)
  have h₆ := gap 5 3 (by decide) (by decide) 35 36 (by norm_num) (by norm_num)
  have h₇ := gap 8 1 (by decide) (by decide) 36 (77 / 2) (by norm_num) (by norm_num)
  have h₈ := gap 7 1 (by decide) (by decide) (121 / 2) 66 (by norm_num) (by norm_num)
  have hsub {u v : ℝ} (huv : u ≤ v) := profile_sub_le D.hP.toIsProfile huv
  have hlo : P (77 / 2 / 220) ≤ 16 / 3 / 220 := by
    linarith [hsub (by norm_num : (23 : ℝ) / 220 ≤ 151 / 6 / 220),
      hsub (by norm_num : (88 : ℝ) / 3 / 220 ≤ 59 / 2 / 220),
      hsub (by norm_num : (33 : ℝ) / 220 ≤ 35 / 220)]
  have hmid := D.hpair (121 / 2 / 220) (121 / 2 / 220) (by norm_num) (by norm_num) (by norm_num)
  unfold windowMass at hmid
  rw [show (121 : ℝ) / 2 / 220 - 1 / 10 = 77 / 2 / 220 by norm_num] at hmid
  linarith [D.hm, hsub (by norm_num : (66 : ℝ) / 220 ≤ 67 / 220)]

end Erdos361.Reciprocal
