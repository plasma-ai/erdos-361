module

public import Erdos361.Exact.BandCountPlateauLower
import Erdos361.Exact.BandHighLower
import all Erdos361.Exact.FifthIntervals
import Mathlib.Algebra.Ring.Parity

/-! # Interval witnesses on the plateau above a reciprocal -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The lower witness survives an increase of the cutoff beyond
n / m. Trimming the complementary witness costs at most the same
number of sites as this increase. -/
theorem outer_plateau_lower {m n N : ℕ} (hm : 7 ≤ m) (hd : m * (m + 1) ∣ n)
    (hbig : 2 * (m * (m + 1)) ≤ n) (hl : n / m ≤ N) (hu : N ≤ n / 2) :
    n / m - n / (m + 1) + (m + 1) / 2 + (m - 2) ≤ intervalMaximumSize N n ∧
    n / 2 - N + (n / m - n / (m + 1)) + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have hU := (Nat.mul_div_cancel' ((dvd_mul_left (m + 1) m).trans hd)).symm
  have hV := (Nat.mul_div_cancel' ((dvd_mul_right m (m + 1)).trans hd)).symm
  have heven := (Nat.mul_div_cancel' ((Nat.two_dvd_mul_add_one m).trans hd)).symm
  have hroom : 2 * m ≤ n / (m + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos m), Nat.mul_assoc]
    exact hbig
  have hUV : n / (m + 1) < n / m := by
    by_contra! h
    have hle := Nat.mul_le_mul_left m h
    rw [Nat.succ_mul] at hU
    omega
  refine ⟨band_plateau_lower (by omega) hU hV hl hroom, ?_⟩
  have hhigh := band_high_lower (by omega) hU heven hUV hV.ge
  have htrim := fifth_trim (n := n) (N := n - N - 1) (M := n - n / m - 1)
  omega

end Erdos361.Reciprocal
