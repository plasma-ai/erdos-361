module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Rows.Row26.Main
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Projection near the order-thirteen bound

Starting at the plateau endpoint, take the last multiple of the
minimum at most n/308. At zero minimum scale this reaches the
order-thirteen bound in the limit. Averaging over every integer
cutoff from x through N counts each member below N - x in x windows.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Finset

/-- An initial projected row can be charged once for each subsequent
period before the farther cutoff. -/
theorem two_band_first_charge {S : AddSubmonoid ℕ} {x N : ℕ} (hx : 0 < x) (hm : x ∈ S)
    (k : ℕ) : semigroupPrefixCard S N + k * (rowResidues S x (N + x)).card ≤
      semigroupPrefixCard S (N + k * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcount := card_rowResidues_add (T := N + k * x + x) hm hx
    rw [ite_eq_right (by omega), add_zero, Nat.add_sub_cancel] at hcount
    have hle := card_le_card (rowResidues_mono S x (show N + x ≤ N + k * x + x by omega))
    rw [Nat.succ_mul, Nat.succ_mul, ← add_assoc, ← add_assoc]
    omega

/-- If the last projected row has density below 4/13, two shorter
rows whose endpoints sum to N + x have combined density above 6/17. -/
theorem two_band_first_average {S : AddSubmonoid ℕ} {N : ℕ}
    (hx : 0 < leastPositive S) (hm : leastPositive S ∈ S) (hN : leastPositive S ≤ N)
    (hupper : 13 * (rowResidues S (leastPositive S) (N + leastPositive S)).card <
      4 * leastPositive S)
    (hmass : 78 * (N + 1) + 58 * leastPositive S < 442 * semigroupPrefixCard S N) :
    ∃ T R : ℕ, T + R = N + leastPositive S ∧
      6 * leastPositive S < 17 * ((rowResidues S (leastPositive S) T).card +
        (rowResidues S (leastPositive S) R).card) := by
  let x := leastPositive S
  let K := N - x + 1
  let F := semigroupPrefixCard S
  let f (i : ℕ) := (rowResidues S x (x + i)).card
  have hsmall (i : ℕ) (hi : i ∈ range x) : F i = 0 := by
    by_contra! h
    exact (mem_range.mp hi).not_ge (leastPositive_le_of_semigroupPrefixCard_pos
      (S := S) (E := i) (Nat.pos_of_ne_zero h)).2
  have htotal : ∑ i ∈ range K, f i = ∑ i ∈ range x, F (K + i) := by
    have heq (i : ℕ) : f i + F i = F (x + i) := by
      have h := card_rowResidues_add (T := x + i) hm hx
      rwa [ite_eq_right (by unfold x; omega), add_zero, Nat.add_sub_cancel_left] at h
    have hsum := sum_congr (rfl : range K = range K) (fun i _ => heq i)
    rw [sum_add_distrib] at hsum
    have h := sum_range_add F x K
    rw [Nat.add_comm x K, sum_range_add, sum_eq_zero hsmall] at h
    omega
  have hlower : x * F (N - x) ≤ ∑ i ∈ range K, f i := by
    rw [htotal]
    have h : ∑ _i ∈ range x, F (N - x) ≤ ∑ i ∈ range x, F (K + i) :=
      sum_le_sum fun i _ => semigroupPrefixCard_mono S (by unfold K; omega)
    simpa only [sum_const, card_range, smul_eq_mul] using h
  have hsize : 6 * K < 34 * F (N - x) := by
    have h := card_rowResidues_add (T := N) hm hx
    rw [ite_eq_right hN.not_gt, add_zero] at h
    have := card_le_card (rowResidues_mono S x (show N ≤ N + x by omega))
    unfold K F x at *
    omega
  by_contra! hbad
  have hp (i : ℕ) (hi : i ∈ range K) : 17 * (f i + f (K - 1 - i)) ≤ 6 * x := by
    have := mem_range.mp hi
    exact hbad (x + i) (x + (K - 1 - i)) (by unfold K x at *; omega)
  have h := sum_le_sum hp
  rw [← mul_sum, sum_add_distrib, sum_range_reflect, sum_const, card_range, smul_eq_mul] at h
  nlinarith only [Nat.mul_lt_mul_of_pos_left hsize hx, hlower, h]

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a B : ℝ}

/-- The last row occupies strictly less than four thirteenths of
the period, but a reverse pair attains more than 6/17. -/
theorem two_band_first_projection (D : TwoBandTerminal U S P a B)
    (hB : B = 921 / 3080) (ha : a = 0) (hd : ∀ᶠ n in U, 4620 ∣ n) :
    ∀ᶠ n in U, let x := leastPositive (S n)
               let Y := ⌊B * n⌋₊ + x
               3 * Y ≤ n ∧ 13 * (rowResidues (S n) x Y).card < 4 * x ∧
               ∃ T R : ℕ, T + R = Y ∧ 6 * x < 17 * ((rowResidues (S n) x T).card +
                 (rowResidues (S n) x R).card) := by
  let x (n : ℕ) := leastPositive (S n)
  let N (n : ℕ) := ⌊B * n⌋₊
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 B) :=
    tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hPN := profileAlongCutoffs U S P D.hP.toIsProfile N B hN
  let F (n : ℕ) := ⌊(1 / 308 : ℝ) * n⌋₊
  let k (n : ℕ) := F n / x n
  have hf : Tendsto (fun n => (F n : ℝ) / n) U (𝓝 (1 / 308)) :=
    tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hk : Tendsto (fun n => ((k n * x n : ℕ) : ℝ) / n) U (𝓝 (1 / 308)) := by
    have hlow := hf.sub D.hP.scale
    rw [ha, sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hf ?_ ?_
    · filter_upwards [D.hS] with n hn
      rw [sub_le_iff_le_add, ← add_div, ← Nat.cast_add]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      apply Nat.cast_le.mpr
      have ht := Nat.lt_mul_div_succ (F n) hn.2
      rw [Nat.mul_succ, Nat.mul_comm] at ht
      exact ht.le
    · exact Eventually.of_forall fun n =>
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)) (Nat.cast_nonneg n)
  have hr := Row26.holds (B + 1 / 308) (by norm_num; linarith) (by norm_num; linarith)
  have hb := profileLeOfThreshold U S P 4620 (B + 1 / 308) _ D.hP.toIsProfile (by linarith)
    (hd.and D.hP.omits) hr
  norm_num at hb
  let M (n : ℕ) := N n + k n * x n
  have hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 (B + 1 / 308)) := by
    simpa only [M, x, Nat.cast_add, add_div] using hN.add hk
  have hPM := profileAlongCutoffs U S P D.hP.toIsProfile M _ hM
  have hupper := ((hPM.sub hPN).const_mul 13).eventually_lt (hk.const_mul 4)
    (by linarith only [hb, D.hm, hB])
  have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left D.hP.le_atTop
  have hmass := (((hN.add hone).const_mul 78).add (D.hP.scale.const_mul 58)).eventually_lt
    (hPN.const_mul 442) (by linarith only [hB, D.hm, ha])
  have hsmall := D.hP.scale.eventually_lt hN (by linarith)
  have hy := (hN.add D.hP.scale).eventually (gt_mem_nhds (show B + a < 1 / 3 by linarith))
  filter_upwards [D.hS, D.hP.le_atTop (eventually_gt_atTop 0), hupper, hmass, hsmall, hy]
    with n hn hn₀ h hp hxN hY
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hx := hn.2
  have hmem := leastPositive_mem_of_pos hx
  rw [← sub_div, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at h
  have hlt : 13 * semigroupPrefixCard (S n) (M n) <
      13 * semigroupPrefixCard (S n) (N n) + 4 * (k n * x n) := by
    rw [mul_sub, sub_lt_iff_lt_add, add_comm] at h
    exact_mod_cast h
  have hrow : 13 * (rowResidues (S n) (x n) (N n + x n)).card < 4 * x n := by
    by_contra! hbad
    have h₁ := Nat.mul_le_mul_left (k n) hbad
    have h₂ := two_band_first_charge (N := N n) hx hmem (k n)
    unfold M x at *
    nlinarith only [hlt, h₁, h₂]
  rw [← add_div, div_lt_iff₀ hn'] at hY
  have hY' : 3 * (N n + x n) ≤ n := by
    exact_mod_cast (show 3 * ((N n : ℝ) + x n) ≤ n by unfold x; linarith only [hY])
  refine ⟨hY', hrow, two_band_first_average hx hmem ?_ hrow ?_⟩
  · exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hxN).le
  · rw [← add_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right hn'] at hp
    exact_mod_cast hp

end Erdos361.Reciprocal
