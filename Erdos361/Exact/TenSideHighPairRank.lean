module

public import Erdos361.UpperBound.General.Rank
public import Erdos361.UpperBound.Shared.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding equality in the doubled-pair certificates at 67/220 -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Four copies of a rank above two ninths pass every quotient test. -/
private theorem ten_side_high_four {e m d : ℕ} (he : Odd e) (hm : 2 * e < 9 * m)
    (hd : 1 < d) (hdv : d ∣ e) (hno : ¬ d ∣ 105) :
    halfSupportRank e d ≤ 4 * (m * d / e) := by
  have h9 : 9 ≤ d := by
    obtain ⟨k, hk⟩ := Odd.of_dvd_nat he hdv
    by_contra! h
    rcases show d = 3 ∨ d = 5 ∨ d = 7 by omega with rfl | rfl | rfl <;> exact hno (by decide)
  unfold halfSupportRank
  split_ifs with h
  · subst d
    rw [Nat.mul_div_cancel _ he.pos]
    omega
  have hpass : 2 * d < 9 * (m * d / e + 1) := by
    refine Nat.lt_of_mul_lt_mul_left (a := e) ?_
    calc
      e * (2 * d) = 2 * e * d := by ring
      _ < 9 * m * d := Nat.mul_lt_mul_of_pos_right hm (by omega)
      _ = 9 * (m * d) := by ring
      _ < 9 * (e * (m * d / e + 1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ _ he.pos) (by decide)
      _ = e * (9 * (m * d / e + 1)) := by ring
  omega

/-- A strict reduction of every height above the minimum preserves
the certificate. Equality therefore fixes all heights, and counting
their widths forces a last rank large enough for four copies. -/
theorem ten_side_high_pair_rank {e m : ℕ} {first : ℕ → ℝ} {t : ℝ}
    (he : Odd e) (ht : t < 1)
    (hmin : ∀ j ∈ Finset.Icc 1 m, 327 / 5000 ≤ first j)
    (hpack : (e : ℝ) * (3 / 55) ≤
      67 / 220 - 327 / 5000 + ∑ j ∈ Finset.Icc 1 m, (67 / 220 - first j))
    (hcap : (67 / 220 - 327 / 5000 +
      ∑ j ∈ Finset.Icc 1 m, (67 / 220 - max (327 / 5000) (t * first j))) / e ≤ 3 / 55)
    (hfour : 1 ≤ m → (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 105 →
      halfSupportRank e d ≤ 4 * (m * d / e)) → 1 / 2 + 327 / 5000 ≤ 4 * first m) :
    False := by
  let g (j : ℕ) := max (327 / 5000) (t * first j)
  have hlt (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : t * first j < first j :=
    mul_lt_of_lt_one_left (by linarith only [hmin j hj]) ht
  have hg (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : g j ≤ first j :=
    max_le (hmin j hj) (hlt j hj).le
  have hbound : 67 / 220 - 327 / 5000 + ∑ j ∈ Finset.Icc 1 m, (67 / 220 - g j) ≤
      3 / 55 * (e : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr he.pos)).mp hcap
  have heq (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : first j = 327 / 5000 := by
    refine le_antisymm ?_ (hmin j hj)
    by_contra! h
    have hstrict : g j < first j := max_lt h (hlt j hj)
    have hsum := Finset.sum_lt_sum (s := Finset.Icc 1 m)
      (fun i hi => sub_le_sub_left (hg i hi) (67 / 220))
      ⟨j, hj, sub_lt_sub_left hstrict _⟩
    linarith only [hsum, hbound, hpack]
  have hbase (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : g j = 327 / 5000 :=
    le_antisymm ((hg j hj).trans_eq (heq j hj)) (le_max_left _ _)
  have hsum {f : ℕ → ℝ} (hf : ∀ j ∈ Finset.Icc 1 m, f j = 327 / 5000) :
      ∑ j ∈ Finset.Icc 1 m, (67 / 220 - f j) = m * (67 / 220 - 327 / 5000 : ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => 67 / 220 - x) (hf j hj)),
      Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hsum hbase] at hbound
  rw [hsum heq] at hpack
  have hcount : 3000 * e = 13153 * (m + 1) := by
    exact_mod_cast (show 3000 * (e : ℝ) = 13153 * ((m : ℝ) + 1) by linarith only [hbound, hpack])
  have hdvd : 13153 ∣ e :=
    (by decide : Nat.Coprime 13153 3000).dvd_of_dvd_mul_left ⟨m + 1, hcount⟩
  have hlarge := Nat.le_of_dvd he.pos hdvd
  have hj : 1 ≤ m := by omega
  have hrep := hfour hj fun _ hd hdv hno =>
    ten_side_high_four he (by omega) hd hdv hno
  rw [heq m (Finset.mem_Icc.mpr ⟨hj, le_rfl⟩)] at hrep
  norm_num at hrep

end Erdos361.Reciprocal
