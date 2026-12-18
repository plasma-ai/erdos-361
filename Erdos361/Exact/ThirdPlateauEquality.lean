module

public import Erdos361.Exact.ThirdPlateauData
import Erdos361.Exact.SevenRampImage
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The equality case at minimum one ninth -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s : ℝ}

/-- The eightfold interval forces the prefix to fill the interval from
one ninth to one eighth. Tripling then puts positive mass in the gap. -/
theorem third_plateau_equality (D : ThirdPlateauData U S P (1 / 9) s)
    (he : P (s - 2 / 9) = 1 / 72) : False := by
  have hP := D.hP
  have hl := D.hl
  have hu := D.hu
  have hp : 0 < P (s - 2 / 9) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, -, hb, hPb, hspan, -, -, -, -, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by linarith) hp
  have hdj : d * j ≤ 1 := by
    by_contra! h
    have hprod : (2 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd1 : d = 1 := le_antisymm ((Nat.le_mul_of_pos_right d hj).trans hdj) hd
  have hj1 : j = 1 := le_antisymm ((Nat.le_mul_of_pos_left j hd).trans hdj) hj
  subst d j
  norm_num at hspan
  have hb' : b = 1 / 8 := by
    refine le_antisymm ?_ (by linarith)
    by_contra! h
    have hhit := hfill 8 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss⟩ := (hhit.and hP.omits).exists
    exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))
  rw [hb'] at hPb
  have hz := profileZeroBelowScale U S P (1 / 9) hP.toIsProfile hP.scale _ le_rfl
  have h₁ := profile_sub_le hP.toIsProfile (show 1 / 9 ≤ s / 3 by linarith)
  have h₂ := profile_sub_le hP.toIsProfile (show (13 : ℝ) / 108 ≤ 1 / 8 by norm_num)
  have hzero : ∀ᶠ n in U, 0 ∈ S n := Eventually.of_forall fun n => (S n).zero_mem
  have h₀ : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) U (𝓝 0) := by simp
  have him := seven_ramp_image (x := fun _ => 0) hP hzero h₀ (by norm_num : 0 < 3)
    (by linarith) (show s / 3 ≤ 13 / 108 by linarith)
  norm_num at him
  rw [show 3 * (s / 3) = s by linarith] at him
  linarith [D.hm, D.hb]

end Erdos361.Reciprocal
