module

public import Erdos361.UpperBound.Rows.Row16.G15TrimGeometry
public import Erdos361.UpperBound.Rows.Row16.R40TinyTrim
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the reversed actual windows in the G15 small-period argument -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row16

/-- The relative half-pair bound is uniform over the reversed slots of each target. -/
def G15PairAllowance {U : Ultrafilter ℕ} (S : ℕ → AddSubmonoid ℕ)
    (x k T : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ∀ i < k n,
    ((rowResidues (S n) (x n) (T n - i * x n)).card : ℝ) +
      (rowResidues (S n) (x n) (T n - (k n - 1 - i) * x n)).card ≤ (1 / 2 + ε) * x n

/-- The finite sum of pair allowances charges each window twice. -/
theorem g15_trim_by_reverse_windows {S : AddSubmonoid ℕ} {x T k : ℕ} {ε : ℝ}
    (hxS : x ∈ S) (hx : 0 < x)
    (hpair : ∀ i < k, ((rowResidues S x (T - i * x)).card : ℝ) +
      (rowResidues S x (T - (k - 1 - i) * x)).card ≤ (1 / 2 + ε) * x) :
    (semigroupPrefixCard S T : ℝ) - semigroupPrefixCard S (T - k * x) ≤
      (1 / 4 + ε / 2) * ((k * x : ℕ) : ℝ) := by
  let F (i : ℕ) := ((rowResidues S x (T - i * x)).card : ℝ)
  have hsum₀ : (semigroupPrefixCard S T : ℝ) - semigroupPrefixCard S (T - k * x) ≤
      ∑ i : Fin k, F i := by
    rw [Fin.sum_univ_eq_sum_range]
    exact r40_trim_by_windows hxS hx T k
  have hrev : ∑ i : Fin k, F i.rev = ∑ i : Fin k, F i := by
    simpa only [Fin.revPerm_apply, Function.comp_apply] using
      Equiv.sum_comp (@Fin.revPerm k) (fun i => F i)
  have hsum : (∑ i : Fin k, (F i + F i.rev)) ≤ ∑ _i : Fin k, (1 / 2 + ε) * x :=
    Finset.sum_le_sum fun i _ => by
      have hr : (i.rev : ℕ) = k - 1 - (i : ℕ) := by rw [Fin.val_rev]; omega
      simpa only [F, hr] using hpair i i.isLt
  rw [Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [Nat.cast_mul]
  linarith only [hsum₀, hsum, show (k : ℝ) * ((1 / 2 + ε) * x) =
    2 * ((1 / 4 + ε / 2) * ((k : ℝ) * x)) by ring]

/-- The reverse-window bound for any retained cutoff selected by whole actual periods.
The uniform relative error is multiplied by the normalized total width. -/
theorem g15_reverse_trim_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s A : ℝ} {x k : ℕ → ℕ} (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hA : A ≤ s)
    (hxmem : ∀ᶠ n in U, x n ∈ S n) (hxpos : ∀ᶠ n in U, 0 < x n)
    (hk : ∀ᶠ n : ℕ in U, k n * x n ≤ ⌊s * n⌋₊)
    (hB : Tendsto (fun n : ℕ => ((⌊s * n⌋₊ - k n * x n : ℕ) : ℝ) / n) U (𝓝 A))
    (hpair : G15PairAllowance (U := U) S x k (fun n => ⌊s * n⌋₊)) :
    P s ≤ P A + (s - A) / 4 := by
  let T (n : ℕ) := ⌊s * n⌋₊
  let B (n : ℕ) := T n - k n * x n
  let W (n : ℕ) : ℝ := ((k n * x n : ℕ) : ℝ) / n
  have hT : Tendsto (fun n : ℕ => (T n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hW : Tendsto W U (𝓝 (s - A)) := by
    apply (hT.sub hB).congr'
    filter_upwards [hk] with n hkn
    dsimp [T, B, W]
    rw [Nat.cast_sub hkn, ← sub_div, sub_sub_cancel]
  have hMass := (hP.tendsto s).sub (Shared.profileAlongCutoffs U S P hP.toIsProfile B A hB)
  have hwidth : 0 ≤ s - A := sub_nonneg.mpr hA
  have hbound (δ : ℝ) (hδ : 0 < δ) : P s - P A ≤ (1 / 4 + δ / 2) * (s - A) := by
    apply le_of_tendsto_of_tendsto hMass (hW.const_mul (1 / 4 + δ / 2))
    filter_upwards [hxmem, hxpos, hpair δ hδ] with n hm hp hc
    have h := div_le_div_of_nonneg_right (g15_trim_by_reverse_windows hm hp hc)
      (Nat.cast_nonneg (α := ℝ) n)
    simpa only [W, B, T, prefixDensity, sub_div, mul_div_assoc] using h
  have hlim : P s - P A ≤ (s - A) / 4 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (s - A + 1)
    have hden : 0 < s - A + 1 := by linarith only [hwidth]
    have hδ : 0 < δ := div_pos hε hden
    have herr : δ * (s - A) ≤ ε := by
      calc δ * (s - A) ≤ δ * (s - A + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = ε := div_mul_cancel₀ _ hden.ne'
    linarith only [hbound δ hδ, herr, hε]
  linarith only [hlim]

/-- The opposite integer cutoffs obey the scalar budget and tail bound
because every slot rounds down from the same top cutoff. -/
theorem actual_reverse_pair_budget {n x k : ℕ} {s H : ℝ} (hn : 0 < n)
    (hA : 0 ≤ s - (k : ℝ) * ((x : ℝ) / n))
    (hbudget : 2 * (2 * s - ((k : ℝ) - 1) * ((x : ℝ) / n)) < 1 + (x : ℝ) / n)
    (hheight : 2 * s - ((k : ℝ) - 1) * ((x : ℝ) / n) - 3 * ((x : ℝ) / n) / 2 ≤ H) :
    let T := ⌊s * n⌋₊
    k * x ≤ T ∧ ∀ i < k,
      let U := T - i * x
      let V := T - (k - 1 - i) * x
      U ≤ T ∧ V ≤ T ∧ 2 * (U + V) + 1 ≤ n + x ∧
        ((U + V : ℕ) : ℝ) - 3 * (x : ℝ) / 2 ≤ H * n := by
  let Y := (x : ℝ) / n
  let T := ⌊s * n⌋₊
  change k * x ≤ T ∧ ∀ i < k, _
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hY : 0 ≤ Y := div_nonneg (Nat.cast_nonneg _) hnR.le
  have hwidth : (k : ℝ) * Y ≤ s := sub_nonneg.mp hA
  have hW : ((k * x : ℕ) : ℝ) ≤ s * n := by
    rw [Nat.cast_mul]
    exact (div_le_iff₀ hnR).mp (by simpa only [Y, mul_div_assoc] using hwidth)
  have hkT : k * x ≤ T := Nat.le_floor hW
  refine ⟨hkT, ?_⟩
  intro i hi
  let j := k - 1 - i
  let U := T - i * x
  let V := T - j * x
  have hij : i + j + 1 = k := by dsimp [j]; omega
  have hiT := (Nat.mul_le_mul_right x hi.le).trans hkT
  have hjT := (Nat.mul_le_mul_right x (show j ≤ k by dsimp [j]; omega)).trans hkT
  have hs₀ : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) hY).trans hwidth
  have hTop : (T : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs₀ hnR.le)
  have hSum : ((U + V : ℕ) : ℝ) / n ≤ 2 * s - ((k : ℝ) - 1) * Y := by
    have hcast : (i : ℝ) + (j : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hij
    have hTop' : (T : ℝ) / n ≤ s := (div_le_iff₀ hnR).mpr hTop
    dsimp only [U, V]
    rw [Nat.cast_add, Nat.cast_sub hiT, Nat.cast_sub hjT, Nat.cast_mul, Nat.cast_mul,
      add_div, sub_div, sub_div, mul_div_assoc, mul_div_assoc]
    change (T : ℝ) / n - (i : ℝ) * Y + ((T : ℝ) / n - (j : ℝ) * Y) ≤ _
    linarith only [hTop', congrArg (fun v : ℝ => v * Y) hcast]
  change U ≤ T ∧ V ≤ T ∧ 2 * (U + V) + 1 ≤ n + x ∧ _
  refine ⟨Nat.sub_le _ _, Nat.sub_le _ _, ?_, ?_⟩
  · have hB : 2 * (((U + V : ℕ) : ℝ) / n) < 1 + Y := by
      linarith only [hSum, hbudget]
    have hB' : (2 : ℝ) * ((U + V : ℕ) : ℝ) < (n : ℝ) + x := by
      have h := mul_lt_mul_of_pos_right hB hnR
      dsimp [Y] at h
      field_simp at h
      exact h
    have hNat : 2 * (U + V) < n + x := by exact_mod_cast hB'
    omega
  · have hTail : ((U + V : ℕ) : ℝ) / n - 3 * Y / 2 ≤ H := by
      linarith only [hSum, hheight]
    change ((U + V : ℕ) : ℝ) - 3 * (x : ℝ) / 2 ≤ H * n
    rw [← div_le_iff₀ hnR, sub_div]
    convert hTail using 1
    dsimp [Y]
    ring

/-- The nearest-period geometry supplies the actual integer cutoffs needed
by the G15 saturated-pair extraction. -/
theorem g15_nearest_pair_budget {n x : ℕ} {s : ℝ} (hn : 0 < n) (hx : 0 < x)
    (hD : 3 * ((x : ℝ) / n) / 2 ≤ 4 * s - 1)
    (hA : 0 ≤ s - (g15TrimCount s ((x : ℝ) / n) : ℝ) * ((x : ℝ) / n)) :
    let k := g15TrimCount s ((x : ℝ) / n)
    let T := ⌊s * n⌋₊
    k * x ≤ T ∧ ∀ i < k,
      let U := T - i * x
      let V := T - (k - 1 - i) * x
      U ≤ T ∧ V ≤ T ∧ 2 * (U + V) + 1 ≤ n + x ∧
        ((U + V : ℕ) : ℝ) - 3 * (x : ℝ) / 2 ≤ (1 - 2 * s) * n := by
  have hY : 0 < (x : ℝ) / n := div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hn)
  have hGeom := g15_nearest_geometry hY hD
  have hD' : 0 < 4 * s - 1 := by linarith only [hD, hY]
  exact actual_reverse_pair_budget hn hA (by linarith only [hGeom.2.2.2.2.1, hD']) hGeom.2.2.2.2.2

/-- A bounded interval for the unrounded retained cutoffs supplies an actual
cutoff limit. Its `1/n` rounding error is paid once, independently of the
number of periods removed. -/
theorem g15_nearest_reverse_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s l u : ℝ} (hP : StandingProfile U S P a) (hl : 0 ≤ l) (hu : u ≤ s)
    (hpos : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hband : ∀ᶠ n : ℕ in U,
      let Y := (leastPositive (S n) : ℝ) / n
      let A := s - (g15TrimCount s Y : ℝ) * Y
      l ≤ A ∧ A ≤ u)
    (hpair : G15PairAllowance (U := U) S (fun n => leastPositive (S n))
      (fun n => g15TrimCount s ((leastPositive (S n) : ℝ) / n)) (fun n => ⌊s * n⌋₊)) :
    ∃ A : ℝ, l ≤ A ∧ A ≤ u ∧ P s ≤ P A + (s - A) / 4 := by
  let x (n : ℕ) := leastPositive (S n)
  let Y (n : ℕ) := (x n : ℝ) / n
  let k (n : ℕ) := g15TrimCount s (Y n)
  let T (n : ℕ) := ⌊s * n⌋₊
  let C (n : ℕ) := s - (k n : ℝ) * Y n
  have hband' : ∀ᶠ n : ℕ in U, l ≤ C n ∧ C n ≤ u := hband
  obtain ⟨A, hAl, hAu, hC⟩ := Shared.boundedTendsto U C l u hband'
  have hs : 0 ≤ s := hl.trans (hAl.trans (hAu.trans hu))
  have hN : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hk : ∀ᶠ n in U, k n * x n ≤ T n := by
    filter_upwards [hband', hN] with n hb hn
    have hC₀ : 0 ≤ C n := hl.trans hb.1
    have hC₁ : ((k n : ℕ) : ℝ) * Y n ≤ s := sub_nonneg.mp hC₀
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    apply Nat.le_floor
    rw [Nat.cast_mul, ← div_le_iff₀ hnR, mul_div_assoc]
    exact hC₁
  have hT : Tendsto (fun n : ℕ => (T n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hW : Tendsto (fun n : ℕ => ((k n * x n : ℕ) : ℝ) / n) U (𝓝 (s - A)) := by
    apply (tendsto_const_nhds.sub hC).congr'
    exact Eventually.of_forall fun n => by simp only [C, Y, sub_sub_cancel, Nat.cast_mul, mul_div_assoc]
  have hB : Tendsto (fun n : ℕ => ((T n - k n * x n : ℕ) : ℝ) / n) U (𝓝 A) := by
    have h := (hT.sub hW).congr' (f₂ := fun n : ℕ => ((T n - k n * x n : ℕ) : ℝ) / n) (by
      filter_upwards [hk] with n hkn
      rw [Nat.cast_sub hkn, sub_div])
    simpa only [sub_sub_cancel] using h
  exact ⟨A, hAl, hAu, g15_reverse_trim_bound hP hs (hAu.trans hu)
    (hpos.mono fun _ hn => Row2.leastPositive_mem hn) hpos hk hB hpair⟩

/-- The reverse-window bound and its retained cutoff range in the lower G15 strip. -/
theorem g15_nearest_trim_lower {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 7 / 24)
    (hpos : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hsmall : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ℝ) / n ≤ 1 / 15)
    (hpair : G15PairAllowance (U := U) S (fun n => leastPositive (S n))
      (fun n => g15TrimCount s ((leastPositive (S n) : ℝ) / n)) (fun n => ⌊s * n⌋₊)) :
    ∃ A : ℝ, 11 / 120 ≤ A ∧ A ≤ 39 / 200 ∧ P s ≤ P A + (s - A) / 4 := by
  apply g15_nearest_reverse_trim hP (by norm_num) (by linarith only [hs₀]) hpos _ hpair
  filter_upwards [hpos, hsmall, hP.le_atTop (eventually_gt_atTop 0)] with n hx hy hn
  exact g15_nearest_lower hs₀ hs₁ (div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hn)) hy

/-- The reverse-window bound, its retained cutoff range and its slanted edge in the upper G15
strip. -/
theorem g15_nearest_trim_upper {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hs₀ : 7 / 24 ≤ s) (hs₁ : s ≤ 8 / 27)
    (hpos : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hsmall : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ℝ) / n ≤ 17 / 200)
    (hpair : G15PairAllowance (U := U) S (fun n => leastPositive (S n))
      (fun n => g15TrimCount s ((leastPositive (S n) : ℝ) / n)) (fun n => ⌊s * n⌋₊)) :
    ∃ A : ℝ, 2 / 27 ≤ A ∧ A ≤ 19 / 120 ∧ s - (6 / 5) * (4 * s - 1) ≤ A ∧
      P s ≤ P A + (s - A) / 4 := by
  have hl : 0 ≤ max (2 / 27 : ℝ) (s - (6 / 5) * (4 * s - 1)) :=
    (by norm_num : (0 : ℝ) ≤ 2 / 27).trans (le_max_left _ _)
  have hu : 19 / 120 ≤ s := by linarith only [hs₀]
  have hband : ∀ᶠ n : ℕ in U,
      let Y := (leastPositive (S n) : ℝ) / n
      let A := s - (g15TrimCount s Y : ℝ) * Y
      max (2 / 27) (s - (6 / 5) * (4 * s - 1)) ≤ A ∧ A ≤ 19 / 120 := by
    filter_upwards [hpos, hsmall, hP.le_atTop (eventually_gt_atTop 0)] with n hx hy hn
    have h := g15_nearest_upper hs₀ hs₁ (div_pos (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hn)) hy
    exact ⟨max_le h.1 h.2.2, h.2.1⟩
  obtain ⟨A, hAl, hAu, hA⟩ := g15_nearest_reverse_trim hP hl hu hpos hband hpair
  exact ⟨A, (le_max_left _ _).trans hAl, hAu, (le_max_right _ _).trans hAl, hA⟩

end Erdos361.Row16
