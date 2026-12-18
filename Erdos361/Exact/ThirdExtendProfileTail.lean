module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.TypedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A full interval above nineteen sixtieths rules out a tail of multiples -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Find a member strictly below one third in the residue class of the target.
A full tail of multiples would supply its complement. -/
theorem third_extend_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} [NeZero e] (hP : StandingProfile U S P a)
    (hl : 19 / 60 < s) (hu : s ≤ 1 / 3) (htail : P s - P (19 / 60) = s - 19 / 60)
    (h : LabelTail U S e 0 (2 / 3)) : False := by
  obtain ⟨t, ht, ht'⟩ := exists_between hl
  have hgap : t - 19 / 60 - P t + P (19 / 60) < (t - 19 / 60) / e := by
    have := div_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (NeZero.pos e) : (0 : ℝ) < e)
    linarith [Shared.profile_sub_le hP.toIsProfile ht'.le]
  obtain ⟨z, ζ, hz, hζ, -, hζt⟩ := exists_shell_residue hP
    (tendsto_floor_mul_div hP.le_atTop (by norm_num)) (tendsto_floor_mul_div hP.le_atTop
      (by linarith)) ht (fun n => (n : ZMod e)) hgap
  obtain ⟨u, hu₁, hu₂⟩ := exists_between (show ζ < 1 / 3 by linarith)
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨n, hn, hns, ⟨hzS, hze⟩, hz', hmem⟩ := (hpos.and
    (hP.omits.and (hz.and ((hζ.eventually (gt_mem_nhds hu₁)).and
      (h (1 / 3 - u) (by linarith)))))).exists
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : (z n : ℝ) ≤ u * n := ((div_lt_iff₀ hn').mp hz').le
  have hzn : z n ≤ n := Nat.cast_le.mp (show (z n : ℝ) ≤ n by
    linarith [mul_lt_mul_of_pos_right hu₂ hn'])
  have hsub : n - z n ∈ S n := hmem _ (by rw [Nat.cast_sub hzn, hze, sub_self])
    (by rw [Nat.cast_sub hzn]; linarith)
  exact hns (by simpa only [Nat.sub_add_cancel hzn] using (S n).add_mem hsub hzS)

end Erdos361.Reciprocal
