module

public import Erdos361.Exact.OuterProfileData
import Erdos361.Exact.OuterTwoFill
import Erdos361.UpperBound.Outer.Bands.ReserveArithmetic
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Excluding large orders for two occupied classes -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At order 2k-2 the join budget is already too small for k ≥ 11.
For k = 10, order 18 divides the target so the comparison starts at 19. -/
private theorem outer_sparse_long_gap {k d : ℕ} (hk : 10 ≤ k) (hd : 2 * k - 2 ≤ d)
    (hexc : k = 10 → d ≠ 18) : topHoleBudget k 2 d * ((d : ℝ) - 1) < 1 := by
  norm_num [topHoleBudget]
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
  rcases eq_or_lt_of_le hk with h | h
  · subst k
    have hd' : (19 : ℝ) ≤ d := by exact_mod_cast (show 19 ≤ d by omega)
    norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ (d : ℝ) - 8 by linarith)]
  have hk' : (11 : ℝ) ≤ k := by exact_mod_cast (show 11 ≤ k by omega)
  have hd' : 2 * (k : ℝ) - 2 ≤ d := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 2 * k ≤ d + 2 by omega)
  calc
    _ ≤ (2 * ((k : ℝ) + 3) - (2 * k - 2)) * (2 * k - 2 - 1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ (d : ℝ) - 9 by linarith)]
    _ < _ := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ (k : ℝ) - 2 by linarith)]

/-- The target is a word of at most d-1 copies of the unit label.
The zero class is dense, so this word requires more holes than
the two classes can afford at any order from 2k-2 onward. -/
theorem outer_sparse_long {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {k : ℕ} (D : OuterProfileData U S P a s k) (hk : 10 ≤ k)
    {d : ℕ} [NeZero d] {u : ZMod d} (hu : IsUnit u) (hd : 2 * k - 2 ≤ d)
    (hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      rowResidues (S n) d ⌊s * n⌋₊ = {0, u}) : False := by
  have hexc : k = 10 → d ≠ 18 := by
    intro hk10 hd18
    obtain ⟨n, hn, _, hdn, _⟩ := (D.hd.and hrow).exists
    have := hn 9 (by omega) (by omega)
    have := hn 2 (by omega) (by omega)
    rw [hd18] at hdn
    omega
  have hd' : (k : ℝ) + 3 < d := by exact_mod_cast (show k + 3 < d by omega)
  have hd₃ : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  have hm : 0 < P s := (sub_pos.mpr D.hl).trans_le ((le_max_right _ _).trans D.hm)
  have hlarge : s < d * P s := (le_mul_bandBase k s).trans_lt
    ((mul_le_mul_of_nonneg_left D.hm (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right hd' hm))
  let : Fact (1 < d) := ⟨by omega⟩
  obtain ⟨l, _, hl, hb⟩ := outer_two_multiplier hu (hrow.mono fun _ h => h.2.1)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U (D.ha.trans D.hs) d
  have hrows := packingRows_of_profile D.hP (NeZero.pos d) (D.ha.trans D.hs) D.hs
    (hrow.mono fun _ h => h.1) hL (hrow.mono fun _ h => h.2.2) hb
  have hsum := (sum_labelMass D.hP.toIsProfile hL).symm.trans
    (sum_eq_of_twoLabels hrows (Finset.Subset.refl _) hu.ne_zero)
  have hdouble : u + u ∉ ({0, u} : Finset (ZMod d)) := by
    intro hin
    rcases Finset.mem_insert.mp hin with h | h
    · have h₂ : ((2 : ℕ) : ZMod d) = 0 := hu.mul_left_cancel (by
        rw [mul_zero, Nat.cast_ofNat, mul_two, h])
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 d).mp h₂)
      omega
    · exact hu.ne_zero (by simpa using Finset.mem_singleton.mp h)
  have hhalf := hrows.closure [u, u] (by simp) (by simpa using hdouble)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at hhalf
  push_cast at hhalf
  have hdense : s < 2 * μ 0 := by linarith only [hlarge, hsum, hhalf]
  have hword := hrows.zero hdense (List.replicate l u) (fun r hr => by
    rw [List.eq_of_mem_replicate hr]
    simp) (by rw [List.sum_replicate])
  simp only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] at hword
  have hl' : (l : ℝ) + 1 ≤ d := by exact_mod_cast (show l + 1 ≤ d by omega)
  have hneed : 1 ≤ (2 * s - d * P s) * ((d : ℝ) - 1) := by
    rw [hsum]
    nlinarith only [hword, mul_nonneg (sub_nonneg.mpr hd₃) (sub_nonneg.mpr (hrows.le 0)),
      mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr (hrows.le u))]
  have hbudget := sub_mul_bandBase_le_topHoleBudget (k := k) (by omega : 2 ≤ d) s
  rw [Nat.cast_ofNat] at hbudget
  have hle := (sub_le_sub_left (mul_le_mul_of_nonneg_left D.hm (Nat.cast_nonneg d))
    (2 * s)).trans hbudget
  exact (outer_sparse_long_gap hk hd hexc).not_ge (hneed.trans
    (mul_le_mul_of_nonneg_right hle (by linarith only [hd₃])))

end Erdos361.Reciprocal
