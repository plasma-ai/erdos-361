module

public import Erdos361.UpperBound.Rows.Row16.FloorTrimGeometry
public import Erdos361.UpperBound.Rows.Row16.G15TrimWindows
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The actual floor-rounded reverse pairs and their retained cutoff -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row16

/-- Integer floor-rounded pairs fit the doubled budget and have the exact
finite geometry bound on physical tail height. -/
theorem floor_reverse_pair_budget {n x : ℕ} {s : ℝ} (hn : 0 < n) (hx : 0 < x)
    (hs : s ≤ 1 / 3) (hD : 2 * ((x : ℝ) / n) ≤ 4 * s - 1) :
    let Y := (x : ℝ) / n
    let k := floorTrimCount s Y
    let T := ⌊s * n⌋₊
    k * x ≤ T ∧ ∀ i < k,
      let U := T - i * x
      let V := T - (k - 1 - i) * x
      U ≤ T ∧ V ≤ T ∧ 2 * (U + V) + 1 ≤ n + x ∧
        ((U + V : ℕ) : ℝ) - 3 * (x : ℝ) / 2 ≤ (1 - 2 * s + floorTrimLoss s Y) * n := by
  have hY : 0 < (x : ℝ) / n := div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hn)
  have hG := floor_trim_geometry hY hD
  exact actual_reverse_pair_budget hn (by linarith only [hG.2.1, hs]) hG.2.2.2.1 hG.2.2.2.2

private theorem floor_trim_eventually {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hs : 8 / 27 ≤ s) (ha : a ≤ 17 / 200)
    (hpos : ∀ᶠ n in U, 0 < leastPositive (S n)) :
    ∀ᶠ n : ℕ in U, 0 < n ∧ 0 < leastPositive (S n) ∧
      2 * ((leastPositive (S n) : ℝ) / n) ≤ 4 * s - 1 := by
  have hsmall : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ℝ) / n < 9 / 100 :=
    hP.scale.eventually (gt_mem_nhds (by linarith only [ha]))
  filter_upwards [hsmall, hpos, hP.le_atTop (eventually_gt_atTop 0)] with n hn hx hn₀
  exact ⟨hn₀, hx, by linarith only [hn, hs]⟩

/-- Uniform natural budgets and limiting real heights of all floor-rounded
reverse pairs. The actual periods may approach the upper threshold from above. -/
theorem floor_reverse_pair_budgets {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825)
    (ha : a ≤ 17 / 200) (hpos : ∀ᶠ n in U, 0 < leastPositive (S n)) :
    let x (n : ℕ) := leastPositive (S n)
    let k (n : ℕ) := floorTrimCount s ((x n : ℝ) / n)
    let T (n : ℕ) := ⌊s * n⌋₊
    let W (n i : ℕ) := T n - i * x n
    let V (n i : ℕ) := T n - (k n - 1 - i) * x n
    (∀ᶠ n in U, k n * x n ≤ T n ∧ ∀ i < k n, 2 * (W n i + V n i) + 1 ≤ n + x n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∀ i < k n,
        ((W n i + V n i : ℕ) : ℝ) - 3 * (x n : ℝ) / 2 ≤ (1 - 2 * s + floorTrimLoss s a + ε) * n := by
  let x (n : ℕ) := leastPositive (S n)
  let k (n : ℕ) := floorTrimCount s ((x n : ℝ) / n)
  let T (n : ℕ) := ⌊s * n⌋₊
  let W (n i : ℕ) := T n - i * x n
  let V (n i : ℕ) := T n - (k n - 1 - i) * x n
  have hs : s ≤ 1 / 3 := by linarith only [hs₁]
  have hN := floor_trim_eventually hP hs₀ ha hpos
  refine ⟨?_, ?_⟩
  · filter_upwards [hN] with n hn
    have h := floor_reverse_pair_budget hn.1 hn.2.1 hs hn.2.2
    exact ⟨h.1, fun i hi => (h.2 i hi).2.2.1⟩
  · intro ε hε
    have hLimit : Tendsto (fun n : ℕ => floorTrimLoss s ((x n : ℝ) / n)) U (𝓝 (floorTrimLoss s a)) :=
      (continuous_floorTrimLoss s).continuousAt.tendsto.comp hP.scale
    have herr := hLimit.eventually (gt_mem_nhds (lt_add_of_pos_right (floorTrimLoss s a) hε))
    filter_upwards [hN, herr] with n hn he
    intro i hi
    have h := ((floor_reverse_pair_budget hn.1 hn.2.1 hs hn.2.2).2 i hi).2.2.2
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [he]) (Nat.cast_nonneg n))

/-- The uniform half-pair cap sums to the limiting quarter charge in the
floor-rounded trim. The retained cutoff error is only the rounding of the top. -/
theorem floor_reverse_trim_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825)
    (ha : a ≤ 17 / 200) (hpos : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hpair : G15PairAllowance (U := U) S (fun n => leastPositive (S n))
      (fun n => floorTrimCount s ((leastPositive (S n) : ℝ) / n)) (fun n => ⌊s * n⌋₊)) :
    ∃ A : ℝ, 1 - 3 * s ≤ A ∧ A ≤ 1 - 3 * s + a ∧ P s ≤ P A + (s - A) / 4 := by
  let x (n : ℕ) := leastPositive (S n)
  let Y (n : ℕ) := (x n : ℝ) / n
  let k (n : ℕ) := floorTrimCount s (Y n)
  let T (n : ℕ) := ⌊s * n⌋₊
  let B (n : ℕ) := T n - k n * x n
  let R (n : ℕ) := (B n : ℝ) / n
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hs' : s ≤ 1 / 3 := by linarith only [hs₁]
  have hT : Tendsto (fun n : ℕ => (T n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hN := floor_trim_eventually hP hs₀ ha hpos
  have hcuts : ∀ᶠ n in U, k n * x n ≤ T n := hN.mono fun n hn =>
    (floor_reverse_pair_budget hn.1 hn.2.1 hs' hn.2.2).1
  have hbounded : ∀ᶠ n in U, 0 ≤ R n ∧ R n ≤ s := by
    filter_upwards [hN] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
    refine ⟨div_nonneg (Nat.cast_nonneg _) hnR.le, (div_le_iff₀ hnR).mpr ?_⟩
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (mul_nonneg hs hnR.le))
  obtain ⟨A, _, hAs, hA⟩ := Shared.boundedTendsto U R 0 s hbounded
  have hLimits : ∀ᶠ n in U, (T n : ℝ) / n - (4 * s - 1) ≤ R n ∧ R n ≤ 1 - 3 * s + Y n := by
    filter_upwards [hN, hcuts] with n hn hc
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
    have hTop : (T n : ℝ) / n ≤ s := (div_le_iff₀ hnR).mpr (Nat.floor_le (mul_nonneg hs hnR.le))
    have hG := floor_trim_geometry (div_pos (Nat.cast_pos.mpr hn.2.1) hnR) hn.2.2
    change (T n : ℝ) / n - (4 * s - 1) ≤ _ ∧ _ ≤ _
    dsimp only [R, B]
    rw [Nat.cast_sub hc, sub_div, Nat.cast_mul, mul_div_assoc]
    exact ⟨by linarith only [hG.2.1], by linarith only [hG.2.2.1, hTop]⟩
  have hAl : 1 - 3 * s ≤ A := by
    have h := le_of_tendsto_of_tendsto (hT.sub_const (4 * s - 1)) hA (hLimits.mono fun _ g => g.1)
    linarith only [h]
  have hAu : A ≤ 1 - 3 * s + a := le_of_tendsto_of_tendsto hA
    (hP.scale.const_add (1 - 3 * s)) (hLimits.mono fun _ g => g.2)
  exact ⟨A, hAl, hAu, g15_reverse_trim_bound hP hs hAs
    (hpos.mono fun _ hx => Row2.leastPositive_mem hx) hpos hcuts hA hpair⟩

end Erdos361.Row16
