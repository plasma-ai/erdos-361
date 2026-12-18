module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Whole-period rounding and exact window telescoping in the R40 tiny cells -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row16

/-- The overlapping reciprocal intervals guarantee a whole-period trim in the
certified band. The floor at its upper endpoint supplies the period count. -/
theorem r40_whole_period {l u A α : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hα : 0 < α) (hαA : α ≤ A) (hJ : 0 < ⌊u / A⌋₊)
    (hover : ((⌊u / A⌋₊ : ℕ) : ℝ) * u ≥ (((⌊u / A⌋₊ : ℕ) : ℝ) + 1) * l) :
    l ≤ ((⌊u / α⌋₊ : ℕ) : ℝ) * α ∧ ((⌊u / α⌋₊ : ℕ) : ℝ) * α ≤ u := by
  let j₀ := ⌊u / A⌋₊
  let j := ⌊u / α⌋₊
  have hu : 0 ≤ u := hl.le.trans hlu
  have hratio := div_le_div_of_nonneg_left hu hα hαA
  have hj : j₀ ≤ j := Nat.floor_le_floor hratio
  have hjR : (0 : ℝ) < j := Nat.cast_pos.mpr (hJ.trans_le hj)
  have hh : (j₀ : ℝ) ≤ j := Nat.cast_le.mpr hj
  have hstep := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hlu)
  have hJover : ((j : ℝ) + 1) * l ≤ (j : ℝ) * u := by
    change (j₀ : ℝ) * u ≥ ((j₀ : ℝ) + 1) * l at hover
    linarith only [hover, hstep]
  have hceil : u < ((j : ℝ) + 1) * α := (div_lt_iff₀ hα).mp (Nat.lt_floor_add_one _)
  have hprod := mul_lt_mul_of_pos_left hceil hjR
  have hcross : ((j : ℝ) + 1) * l < ((j : ℝ) + 1) * ((j : ℝ) * α) := by
    linarith only [hprod, hJover]
  have hlower := (lt_of_mul_lt_mul_left hcross (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)).le
  exact ⟨hlower, (le_div_iff₀ hα).mp (Nat.floor_le (div_nonneg hu hα.le))⟩

/-- Choose a whole-period trim on the ultrafilter. At positive scale the period
count may stay fixed, even at the upper endpoint of the tiny scale interval.
At zero scale the count varies with the actual least period. -/
theorem r40_tiny_trim_cutoffs {U : Ultrafilter ℕ} {x : ℕ → ℕ} {a l u : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hpos : ∀ᶠ n in U, 0 < x n) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 1000)
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1 / 4) {j₀ : ℕ}
    (hj₀ : j₀ = ⌊u / (1 / 1000 : ℝ)⌋₊) (hJ : 0 < j₀)
    (hover : ((j₀ : ℝ) + 1) * l ≤ (j₀ : ℝ) * u) :
    ∃ (j : ℕ → ℕ) (w : ℝ), l ≤ w ∧ w ≤ u ∧
      Tendsto (fun n => ((j n * x n : ℕ) : ℝ) / n) U (𝓝 w) ∧
      (∀ᶠ n in U, j n * x n ≤ ⌊(1 / 4 : ℝ) * n⌋₊) ∧
      Tendsto (fun n : ℕ => ((⌊(1 / 4 : ℝ) * n⌋₊ - j n * x n : ℕ) : ℝ) / n)
        U (𝓝 (1 / 4 - w)) := by
  rw [hj₀] at hJ hover
  have hUₙ : ∀ᶠ n : ℕ in U, 0 < n := hU (eventually_gt_atTop 0)
  obtain ⟨j, w, hwl, hwu, hw⟩ :
      ∃ (j : ℕ → ℕ) (w : ℝ), l ≤ w ∧ w ≤ u ∧
        Tendsto (fun n : ℕ => ((j n * x n : ℕ) : ℝ) / n) U (𝓝 w) := by
    by_cases ha : 0 < a
    · let j := ⌊u / a⌋₊
      have hwhole := r40_whole_period hl hlu ha ha₁ hJ hover
      refine ⟨fun _ => j, (j : ℝ) * a, hwhole.1, hwhole.2, ?_⟩
      simpa only [Nat.cast_mul, mul_div_assoc] using hx.const_mul (j : ℝ)
    · have ha' : a = 0 := le_antisymm (le_of_not_gt ha) ha₀
      let j (n : ℕ) := ⌊u / ((x n : ℝ) / n)⌋₊
      have hsmall : ∀ᶠ n in U, (x n : ℝ) / n < 1 / 1000 :=
        hx.eventually (gt_mem_nhds (by rw [ha']; norm_num))
      have hband : ∀ᶠ n in U, l ≤ ((j n * x n : ℕ) : ℝ) / n ∧ ((j n * x n : ℕ) : ℝ) / n ≤ u := by
        filter_upwards [hpos, hUₙ, hsmall] with n hxn hn hsmall
        have hα : (0 : ℝ) < (x n : ℝ) / n := div_pos (Nat.cast_pos.mpr hxn) (Nat.cast_pos.mpr hn)
        simpa only [Nat.cast_mul, mul_div_assoc] using r40_whole_period hl hlu hα hsmall.le hJ hover
      obtain ⟨w, hwl, hwu, hw⟩ := Shared.boundedTendsto U (fun n => ((j n * x n : ℕ) : ℝ) / n) l u hband
      exact ⟨j, w, hwl, hwu, hw⟩
  have hb : ∀ᶠ n in U, j n * x n ≤ ⌊(1 / 4 : ℝ) * n⌋₊ := by
    filter_upwards [hUₙ, hw.eventually (gt_mem_nhds (hwu.trans_lt hu))] with n hn htrim
    exact Nat.le_floor ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp htrim).le
  have hQuarter : Tendsto (fun n : ℕ => (⌊(1 / 4 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (1 / 4)) :=
    Shared.tendsto_div_of_abs_sub_le hU (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num)))
  refine ⟨j, w, hwl, hwu, hw, hb, (hQuarter.sub hw).congr' ?_⟩
  filter_upwards [hb] with n hn
  rw [Nat.cast_sub hn, sub_div]

/-- Trimming any integer number of whole periods charges each projected window
once. The extra zero phase in a clipped window only increases the count. -/
theorem r40_trim_by_windows {S : AddSubmonoid ℕ} {x : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (T j : ℕ) :
    (semigroupPrefixCard S T : ℝ) - semigroupPrefixCard S (T - j * x) ≤
      ∑ i ∈ Finset.range j, ((rowResidues S x (T - i * x)).card : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hStep := Shared.card_rowResidues_add (T := T - j * x) hxS hx
    have hNat : semigroupPrefixCard S (T - j * x) ≤
        (rowResidues S x (T - j * x)).card + semigroupPrefixCard S (T - j * x - x) := by omega
    have hR : (semigroupPrefixCard S (T - j * x) : ℝ) ≤
        (rowResidues S x (T - j * x)).card + semigroupPrefixCard S (T - j * x - x) := by exact_mod_cast hNat
    rw [Finset.sum_range_succ, Nat.succ_mul, ← Nat.sub_sub]
    linarith only [ih, hR]

/-- The portion above the quarter cutoff costs at most one extra period beyond
its own width, with no additive loss for individual windows. -/
theorem r40_clip_quarter_finite {S : AddSubmonoid ℕ} {x T Q : ℕ} {rate : ℝ}
    (hxS : x ∈ S) (hx : 0 < x) (hQT : Q ≤ T) (hrate : 0 ≤ rate)
    (hcap : ∀ W ≤ T, ((rowResidues S x W).card : ℝ) ≤ rate * x) :
    (semigroupPrefixCard S T : ℝ) - semigroupPrefixCard S Q ≤
      rate * (((T - Q : ℕ) : ℝ) + x) := by
  let D := T - Q
  let j := (D + (x - 1)) / x
  have hm : j * x + (D + (x - 1)) % x = D + (x - 1) := by
    simpa only [j, Nat.mul_comm] using Nat.div_add_mod (D + (x - 1)) x
  have hrem := Nat.mod_lt (D + (x - 1)) hx
  have hlower : D ≤ j * x := by omega
  have hcover : T - j * x ≤ Q := by dsimp only [D] at hlower; omega
  have hj : j * x ≤ T - Q + x := by change _ ≤ D + x; omega
  have hmono : (semigroupPrefixCard S (T - j * x) : ℝ) ≤ semigroupPrefixCard S Q :=
    Nat.cast_le.mpr (Shared.semigroupPrefixCard_mono S hcover)
  have hTrim := r40_trim_by_windows hxS hx T j
  have hsum : (∑ i ∈ Finset.range j, ((rowResidues S x (T - i * x)).card : ℝ)) ≤
      (j : ℝ) * (rate * x) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range j) fun i _ => hcap (T - i * x) (Nat.sub_le _ _))
  have hjR : (j : ℝ) * x ≤ ((T - Q : ℕ) : ℝ) + x := by exact_mod_cast hj
  have hj' := mul_le_mul_of_nonneg_left hjR hrate
  linarith only [hmono, hTrim, hsum, hj']

end Erdos361.Row16
