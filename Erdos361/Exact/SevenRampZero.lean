module

public import Erdos361.UpperBound.General.SaturatedPair
import all Erdos361.Exact.FourSmallTail
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Three-sevenths growth at zero minimum scale -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- The reverse pairs cover all but a remainder below the period. -/
private theorem seven_ramp_reverse {S : AddSubmonoid ℕ} {x T : ℕ}
    (hx : 0 < x) (hxS : x ∈ S)
    (hm : (x : ℝ) + 1 / 4 * T < semigroupPrefixCard S T) :
    ∃ u v : ℕ, u ≤ v ∧ u + v ≤ T + 2 * x ∧
      1 / 2 * (x : ℝ) < (rowResidues S x u).card + ((rowResidues S x v).card : ℝ) := by
  set k := T / x
  have hle : k * x ≤ T := Nat.div_mul_le_self _ _
  have hlt : T < k * x + x := by
    have := Nat.lt_mul_div_succ T hx
    rw [Nat.mul_succ, Nat.mul_comm x] at this
    exact this
  by_contra! hno
  have hcount := Row2.finite_reverse (rate := 1 / 2) hxS hx hle (by
    intro i hi
    have hleft := Nat.mul_le_mul_right x hi.le
    have hright := Nat.mul_le_mul_right x (show k - 1 - i ≤ k by omega)
    have hpair : i * x + (k - 1 - i) * x + x = k * x := by
      rw [← Nat.add_mul, ← Nat.succ_mul, show (i + (k - 1 - i)).succ = k by omega]
    rcases le_total (T - i * x) (T - (k - 1 - i) * x) with h | h
    · exact hno _ _ h (by omega)
    · rw [add_comm]
      exact hno _ _ h (by omega))
  have hr : (semigroupPrefixCard S (T - k * x) : ℝ) ≤ x := by
    exact_mod_cast (Shared.semigroupPrefixCard_le_self S (T - k * x)).trans
      (by omega : T - k * x ≤ x)
  linarith only [hm, hcount, hr, (Nat.cast_le (α := ℝ)).mpr hle]

/-- A saturated quotient has at least three sevenths of its labels filled.
Its order is at most the physical period, so the error is uniform in the order. -/
private theorem seven_ramp_blocks {S : AddSubmonoid ℕ} {n x T R : ℕ}
    (hn : n ∉ S) (h30 : 30 ∣ n) (hx : 0 < x) (hxS : x ∈ S)
    (hm : (x : ℝ) + 1 / 4 * T < semigroupPrefixCard S T)
    (hbudget : 2 * T + 3 * x < n) (hTR : T ≤ R) :
    3 * R + 7 * semigroupPrefixCard S T ≤ 7 * semigroupPrefixCard S R + 3 * T + 15 * x := by
  classical
  by_cases hle : T + 4 * x ≤ R
  · obtain ⟨u, v, huv, hsum, hgt⟩ := seven_ramp_reverse hx hxS hm
    have hstrict : x < 2 * ((rowResidues S x u).card + (rowResidues S x v).card) := by
      exact_mod_cast (show (x : ℝ) < 2 * ((rowResidues S x u).card +
        ((rowResidues S x v).card : ℝ)) by linarith only [hgt])
    obtain ⟨e, A, B, h⟩ := halfWordSaturatedWindow hxS hx hn
      (even_iff_two_dvd.mpr ((by decide : 2 ∣ 30).trans h30)) huv (by omega) hstrict
    let _ : NeZero e := ⟨h.orderPos.ne'⟩
    have hlo : 7 ≤ e := by
      by_contra! hlt
      have hodd := Nat.odd_iff.mp h.orderOdd
      apply h.targetNotDvd
      refine dvd_trans ?_ h30
      rcases show e = 1 ∨ e = 3 ∨ e = 5 by omega with rfl | rfl | rfl <;> decide
    have hhi := Nat.le_of_dvd hx h.orderDvd
    have hsize : 3 * e ≤ 7 * (A + B).card := by have := h.halfRank; omega
    have hcount := four_small_blocks (S := S) hsize hle (by
      intro z hz hcut
      refine h.tail z hz ?_
      have hr : (u : ℝ) + v + 2 * e ≤ z := by
        exact_mod_cast (show u + v + 2 * e ≤ z by omega)
      linarith only [hr, Nat.cast_nonneg (α := ℝ) x])
    have := Shared.semigroupPrefixCard_mono S (show T ≤ T + 4 * x by omega)
    omega
  · have := Shared.semigroupPrefixCard_mono S hTR
    omega

/-- At zero minimum scale a prefix above the quarter line forces growth
at rate at least three sevenths up to the central interval. -/
theorem seven_ramp_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s : ℝ} (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 0 < s) (hu : s < 11 / 24) (hm : s / 4 < P s) :
    3 * (11 / 24 - s) / 7 ≤ P (11 / 24) - P s := by
  let x (n : ℕ) := leastPositive (S n)
  let T (n : ℕ) := ⌊s * n⌋₊
  have hT (n : ℕ) : (T n : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hgap := ((hP.tendsto s).sub hP.scale).eventually
    (lt_mem_nhds (show 1 / 4 * s < P s - 0 by linarith))
  have hL := Shared.tendsto_div_of_abs_sub_le hP.le_atTop
    (Eventually.of_forall (Shared.abs_floor_sub_le hl.le))
  have hR := Shared.tendsto_div_of_abs_sub_le hP.le_atTop
    (Eventually.of_forall (Shared.abs_floor_sub_le (hl.trans hu).le))
  suffices 3 * (11 / 24) + 7 * P s ≤ 7 * P (11 / 24) + 3 * s + 15 * 0 by linarith
  refine le_of_tendsto_of_tendsto ((hR.const_mul 3).add ((hP.tendsto s).const_mul 7))
    ((((hP.tendsto (11 / 24)).const_mul 7).add (hL.const_mul 3)).add (hP.scale.const_mul 15)) ?_
  filter_upwards [hP.omits, hS, hgap, hP.le_atTop (eventually_gt_atTop 0),
    hP.scale.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 36))]
    with n ho hs hg hn hx
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : T n ≤ ⌊11 / 24 * (n : ℝ)⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right hu.le hn'.le)
  have hmass : (x n : ℝ) + 1 / 4 * T n < semigroupPrefixCard (S n) (T n) := by
    change _ < (semigroupPrefixCard (S n) (T n) : ℝ) / n - (x n : ℝ) / n at hg
    rw [← sub_div] at hg
    linarith only [(lt_div_iff₀ hn').mp hg, hT n]
  have hbudget : 2 * T n + 3 * x n < n := by
    change (x n : ℝ) / n < _ at hx
    exact_mod_cast (show 2 * (T n : ℝ) + 3 * x n < n by
      linarith only [(div_lt_iff₀ hn').mp hx, hT n, mul_lt_mul_of_pos_right hu hn'])
  have h := seven_ramp_blocks ho hs.1 hs.2 (Row2.leastPositive_mem hs.2) hmass hbudget hle
  simp only [prefixDensity, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hn']
  exact_mod_cast h

end Erdos361.Reciprocal
