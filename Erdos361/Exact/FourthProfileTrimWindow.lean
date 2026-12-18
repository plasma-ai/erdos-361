module

public import Erdos361.Exact.FourthProfileTrimFixed
import Erdos361.UpperBound.Anchors.A10.P8HighCount
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Bands.Mixed
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.T3.Hull
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The last window and a shorter prefix at seven thirtieths

Use four copies of the full prefix and one ending just before
the minimum plus n/15. This covers the prefix below the last
window throughout the range of minima under consideration.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem fourth_trim_diverging {E Z e : ℕ → ℕ} {u v : ℝ}
    (hP : StandingProfile U S P a)
    (hw : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (E n)).card : ℝ) / n)
      U (𝓝 u))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (Z n)).card : ℝ) / n)
      U (𝓝 v))
    (hf : ∀ᶠ n in U, FourthTrimRows (S n) n (E n) (Z n) (e n))
    (he : Tendsto e (U : Filter ℕ) atTop) : 4 * u + v ≤ a := by
  have hr := (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).comp he
  have hx : Tendsto (fun n => (leastPositive (S n) : ℝ) / n * (1 + (3 : ℝ) / e n)) U
      (𝓝 a) := by
    simpa using hP.scale.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hr)
  apply le_of_tendsto_of_tendsto ((hw.const_mul 4).add hz) hx
  filter_upwards [hf] with n hn
  obtain ⟨he, -, -, hsum, h₁, h₂⟩ := hn
  have hj (Y : ℕ) : 1 ≤ (rowResidues (S n) (e n) Y).card :=
    Finset.card_pos.mpr ⟨0, zero_mem_rowResidues _ _ _⟩
  have hbound {m j : ℕ} (h : m * e n ≤ j * leastPositive (S n)) :
      (e n : ℝ) * (m / (n : ℝ)) ≤ (leastPositive (S n) : ℝ) / n * j := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, mul_comm (e n : ℝ),
      mul_comm (leastPositive (S n) : ℝ)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)
  have h := mixedRowMass_le_indexTail (d := e n) (D := e n) (r := 4) (u := 1)
    he le_rfl (by decide) (by decide) (by positivity) (hj (E n)) (hj (Z n))
    (by
      have hj₁ := hj (E n)
      have hj₂ := hj (Z n)
      omega) (hbound h₁) (hbound h₂)
  norm_num at h ⊢
  exact h

/-- The mixed word has only diverging quotient orders. The shorter
prefix ends below twice the minimum, so its window counts it all. -/
private theorem fourth_trim_window (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 1 / 10 ≤ a) (hu : a ≤ 2 / 15) (hm : P (7 / 30) = 1 / 30) :
    4 * (1 / 30 - P (7 / 30 - a)) + P (a + 1 / 15) ≤ a := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let E (n : ℕ) := ⌊(7 / 30 : ℝ) * n⌋₊
  let Z (n : ℕ) := x n + n / 15 - 1
  have hx := leastPositive_actualPeriod hP (by linarith)
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (7 / 30)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hZ : Tendsto (fun n => (Z n : ℝ) / n) U (𝓝 (a + 1 / 15)) := by
    have hδ : Tendsto (fun n : ℕ => (((n / 15 - 1 : ℕ) : ℝ)) / n) U (𝓝 (1 / 15)) := by
      apply tendsto_div_of_abs_sub_le (K := 2) hP.le_atTop
      refine Eventually.of_forall fun n => ?_
      have h₁ : 15 * (((n / 15 - 1 : ℕ) : ℝ)) ≤ n ∧
          (n : ℝ) ≤ 15 * (((n / 15 - 1 : ℕ) : ℝ)) + 30 :=
        by exact_mod_cast (show 15 * (n / 15 - 1) ≤ n ∧ n ≤ 15 * (n / 15 - 1) + 30 by omega)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine (hP.scale.add hδ).congr' ?_
    filter_upwards [hP.le_atTop (eventually_ge_atTop 15)] with n hn
    rw [← add_div, ← Nat.cast_add, show leastPositive (S n) + (n / 15 - 1) = Z n by
      unfold Z x; omega]
  have hw := projectedPrefixLimit U S P x a hP.toIsProfile hx E _ hE
  have hz := projectedPrefixLimit U S P x a hP.toIsProfile hx Z _ hZ
  have hcuts : ∀ᶠ n : ℕ in U, ⌊(7 / 30 - a) * n⌋₊ ≤ Z n ∧ Z n ≤ E n := by
    have hc : Tendsto (fun n : ℕ => (⌊(7 / 30 - a) * n⌋₊ : ℝ) / n) U (𝓝 (7 / 30 - a)) :=
      tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by linarith)))
    filter_upwards [hc.eventually_lt hZ (by linarith), hZ.eventually_lt hE (by linarith),
      hP.le_atTop (eventually_gt_atTop 0)] with n h₁ h₂ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨Nat.cast_le.mp ((div_lt_div_iff_of_pos_right hn').mp h₁).le,
      Nat.cast_le.mp ((div_lt_div_iff_of_pos_right hn').mp h₂).le⟩
  have hex : ∀ᶠ n in U, ∃ e, FourthTrimRows (S n) n (E n) (Z n) e := by
    filter_upwards [hS, hx.mem, hP.omits] with n hn hxS ho
    have hle : 30 * E n ≤ 7 * n := by
      have h := Nat.floor_le (show (0 : ℝ) ≤ 7 / 30 * n by positivity)
      exact_mod_cast (show 30 * (E n : ℝ) ≤ 7 * n by unfold E; linarith)
    have hbudget : 4 * E n + 1 * Z n + 1 ≤ n + leastPositive (S n) := by
      unfold Z x
      omega
    obtain ⟨e, he, hd, -, hm, hr, hc, hc'⟩ :=
      Row0.mixedWord_quotient hxS hn.2 ho (by decide : 1 ≤ 1) hbudget
    rw [one_smul] at hm
    exact ⟨e, he, hd, hm, by omega, hc, hc'⟩
  let e (n : ℕ) := Classical.epsilon (FourthTrimRows (S n) n (E n) (Z n))
  have he : ∀ᶠ n in U, FourthTrimRows (S n) n (E n) (Z n) (e n) :=
    hex.mono fun _ h => Classical.epsilon_spec h
  rcases A10.mixed_const_or_tendsto U e with ⟨d, hd⟩ | hd
  · exact (fourth_trim_fixed hP hS ha hu hm hE hw hcuts (e := d)
      ((he.and hd).mono fun _ h => h.2 ▸ h.1)).elim
  have h := fourth_trim_diverging hP hw hz he hd
  unfold windowMass at h
  rwa [hm, add_sub_cancel_left, profileZeroBelowScale U S P a hP.toIsProfile hP.scale _
    (show 1 / 15 ≤ a by linarith), sub_zero] at h

/-- Large minima would force mass zero through one fifth, and
four sums from the last thirtieth then complete the minimum. -/
theorem fourth_trim_short_prefix (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 1 / 10 ≤ a) (hu : a ≤ 2 / 15) (hm : P (7 / 30) = 1 / 30) :
    a < 7 / 60 ∧ (4 / 30 - a) / 3 ≤ P (7 / 30 - a) := by
  have h := fourth_trim_window hP hS ha hu hm
  have hle := profile_monotone hP.toIsProfile (show 7 / 30 - a ≤ a + 1 / 15 by linarith)
  refine ⟨?_, by linarith⟩
  by_contra! hl
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _
    (show 7 / 30 - a ≤ a by linarith)
  have hp := profile_nonneg hP.toIsProfile (a + 1 / 15)
  have he : a + 1 / 15 = 1 / 5 := by linarith
  rw [he] at h hp
  have hx := leastPositive_actualPeriod hP (by linarith)
  have hf := T3.hull_le hP hx.mem hP.scale 4 1 (by decide)
    (by norm_num : (1 : ℝ) / 5 ≤ 7 / 30) (by norm_num; linarith)
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul] at hf
  rcases le_max_iff.mp hf with h' | h' <;> linarith

end Erdos361.Reciprocal
