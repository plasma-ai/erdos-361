module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Anchor A1 with two windows: fivefold growth

On `6/55 ≤ a ≤ 153/1100` the short prefix `X_n = S_n ∩ [x_n, ⌊c n⌋ - x_n]` of mass `p` and span
`w` is a Lev donor. With difference step `1`, Lev's growth inequality gives
`|5 X_n| ≥ (p + ∑_{h=2}^5 min(w, h p)) n - o(n)`. Below `x_n` past its least member the fivefold
sum injects modulo `x_n`, losing at most `(5w - a)₊ n` points, and its residues miss the
complements of the residues of the prefix through any cutoff `T` with `T + 5 max X_n < n + x_n`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A1

open Shared

/-- Lev's growth inequality for a donor in real numbers, with the rounding absorbed. -/
theorem card_nsmul_add_min_le_cast {X : Finset ℕ} {lo hi : ℕ} (hlo : lo ∈ X) (hhi : hi ∈ X)
    (hX : X ⊆ Finset.Icc lo hi) (hstep : differenceStep X lo = 1) (hcard : 3 ≤ X.card)
    (j k : ℕ) (hjk : j + 1 = k) :
    ((j • X).card : ℝ) + min ((hi - lo : ℕ) : ℝ) (k * X.card) - (2 * k - 1) ≤ (k • X).card := by
  subst hjk
  have h := Anchors.card_nsmul_add_min_le hlo hhi hX hstep hcard j
  have h' : (((j • X).card + min (hi - lo) ((j + 1) * (X.card - 2) + 1) : ℕ) : ℝ) ≤
      (((j + 1) • X).card : ℕ) := by
    exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_min] at h'
  push_cast [Nat.cast_sub (show 2 ≤ X.card by omega)] at h' ⊢
  have : min ((hi - lo : ℕ) : ℝ) ((j + 1) * X.card) - (2 * (j + 1) - 1) ≤
      min ((hi - lo : ℕ) : ℝ) ((j + 1) * (X.card - 2) + 1) :=
    le_min (by linarith [min_le_left ((hi - lo : ℕ) : ℝ) ((j + 1) * X.card)])
      (by linarith [min_le_right ((hi - lo : ℕ) : ℝ) ((j + 1) * X.card)])
  linarith

/-- The lower bound `N + ∑_{h=2}^5 min(L, hN) - (5L - x)₊ + R` for the residues modulo `x` of the
fivefold sum of a donor of size `N` and span `L` and of a prefix with `R` residues. -/
def fivefoldBound (N L x R : ℝ) : ℝ :=
  N + min L (2 * N) + min L (3 * N) + min L (4 * N) + min L (5 * N) - max (5 * L - x) 0 + R

theorem fivefoldBound_div (N L x R : ℝ) {c : ℝ} (hc : 0 < c) :
    fivefoldBound (N / c) (L / c) (x / c) (R / c) = fivefoldBound N L x R / c := by
  have hmax : max (5 * (L / c) - x / c) 0 = max (5 * L - x) 0 / c := by
    rw [show 5 * (L / c) - x / c = (5 * L - x) / c by ring]
    rcases le_total (5 * L - x) 0 with h | h
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hc.le), max_eq_right h, zero_div]
    · rw [max_eq_left (div_nonneg h hc.le), max_eq_left h]
  have hmin (k : ℝ) : min (L / c) (k * (N / c)) = min L (k * N) / c := by
    rw [mul_div_assoc', min_div_div_right hc.le]
  unfold fivefoldBound
  rw [hmax, hmin, hmin, hmin, hmin]
  ring

/-- **Fivefold growth, finite form.** Let a donor `X ⊆ [lo, hi]` of members of `S`, containing both
endpoints, with `lo ∈ S` positive, have difference step `1` and at least three members, and let
`T + 5 hi < n + lo` with `n ∉ S`. The residues modulo `lo` of `5 X` and of the prefix through `T`
number at most `lo`. -/
theorem fivefold_le {S : AddSubmonoid ℕ} {n : ℕ} {X : Finset ℕ} {lo hi T : ℕ}
    (hn : n ∉ S) (hXS : ∀ x ∈ X, x ∈ S) (hlo : lo ∈ X) (hhi : hi ∈ X)
    (hX : X ⊆ Finset.Icc lo hi) (hstep : differenceStep X lo = 1) (hcard : 3 ≤ X.card)
    (hlo0 : 0 < lo) (hT : T + 5 * hi < n + lo) :
    fivefoldBound X.card (hi - lo : ℕ) lo (rowResidues S lo T).card ≤ lo + 25 := by
  classical
  have hlohi := (Finset.mem_Icc.mp (hX hlo)).2
  -- Lev's growth inequality from `X` to `5 X`.
  have r1 := card_nsmul_add_min_le_cast hlo hhi hX hstep hcard 1 2 rfl
  have r2 := card_nsmul_add_min_le_cast hlo hhi hX hstep hcard 2 3 rfl
  have r3 := card_nsmul_add_min_le_cast hlo hhi hX hstep hcard 3 4 rfl
  have r4 := card_nsmul_add_min_le_cast hlo hhi hX hstep hcard 4 5 rfl
  rw [one_nsmul] at r1
  push_cast at r1 r2 r3 r4
  -- Reduction modulo `lo` loses at most the excess of the span of `5 X` over `lo`.
  have hp5 := Anchors.card_le_card_image_natCast_add (y := lo) (Anchors.nsmul_subset_Icc hX 5)
  have r5 : ((5 • X).card : ℝ) ≤ ((5 • X).image (fun z : ℕ => (z : ZMod lo))).card +
      (max (5 * ((hi - lo : ℕ) : ℝ) - lo) 0 + 1) := by
    have h : (((5 • X).card : ℕ) : ℝ) ≤
        ((((5 • X).image (fun z : ℕ => (z : ZMod lo))).card + (5 * (hi - lo) + 1 - lo) : ℕ) :
          ℝ) := by
      exact_mod_cast hp5
    rw [Nat.cast_add, natCast_sub_eq_max] at h
    push_cast at h
    have : max (5 * ((hi - lo : ℕ) : ℝ) + 1 - lo) 0 ≤ max (5 * ((hi - lo : ℕ) : ℝ) - lo) 0 + 1 :=
      max_le (by linarith [le_max_left (5 * ((hi - lo : ℕ) : ℝ) - lo) 0])
        (by linarith [le_max_right (5 * ((hi - lo : ℕ) : ℝ) - lo) 0])
    linarith
  -- The residues of `5 X` and of the prefix through `T` are disjoint after reflection.
  have hdisj := Anchors.card_image_add_card_image_le hn (hXS lo hlo) hlo0 (U := 5 • X)
    (V := (Finset.range (T + 1)).filter (· ∈ S)) (fun u hu => Anchors.mem_of_mem_nsmul hXS hu)
    (fun v hv => (Finset.mem_filter.mp hv).2) (by
      intro u hu v hv
      have := Finset.mem_Icc.mp (Anchors.nsmul_subset_Icc hX 5 hu)
      have := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      omega)
  have r6 : (((5 • X).image (fun z : ℕ => (z : ZMod lo))).card : ℝ) +
      (rowResidues S lo T).card ≤ lo := by
    exact_mod_cast hdisj
  unfold fivefoldBound
  linarith

/-- **Fivefold growth.** Let the donor `X n` of members of `S n` run from the least positive
member to `hi n`, with difference step `1`, mass `p` and span `w`, and let the cutoffs
`T n ~ u n` keep `T n + 5 hi n < n + x_n`. Then
`p + ∑_{h=2}^5 min(w, h p) - (5w - a)₊ + Z_a(u) ≤ a`. -/
theorem fivefold_limit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a p w u : ℝ}
    (hP : StandingProfile U S P a) (ha0 : 0 < a) {X : ℕ → Finset ℕ} {hi T : ℕ → ℕ}
    (hev : ∀ᶠ n in U, (∀ x ∈ X n, x ∈ S n) ∧ leastPositive (S n) ∈ X n ∧ hi n ∈ X n ∧
      X n ⊆ Finset.Icc (leastPositive (S n)) (hi n) ∧
      differenceStep (X n) (leastPositive (S n)) = 1 ∧ 3 ≤ (X n).card ∧
      T n + 5 * hi n < n + leastPositive (S n))
    (hX : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 p))
    (hw : Tendsto (fun n => ((hi n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 w))
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 u)) :
    fivefoldBound p w a (windowMass P a u) ≤ a := by
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha0
  have hR := projectedPrefixLimit U S P _ a hP.toIsProfile hy T u hT
  have hlim : Tendsto (fun n => fivefoldBound (((X n).card : ℝ) / n)
      (((hi n - leastPositive (S n) : ℕ) : ℝ) / n) ((leastPositive (S n) : ℝ) / n)
      (((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)) U
      (𝓝 (fivefoldBound p w a (windowMass P a u))) := by
    unfold fivefoldBound
    exact ((((((hX.add (hw.min (hX.const_mul 2))).add (hw.min (hX.const_mul 3))).add
      (hw.min (hX.const_mul 4))).add (hw.min (hX.const_mul 5))).sub
        (((hw.const_mul 5).sub hy.tendsto).max tendsto_const_nhds)).add hR)
  have hbound : Tendsto (fun n => (leastPositive (S n) : ℝ) / n + 25 / n) U (𝓝 a) := by
    simpa using hy.tendsto.add ((tendsto_const_div_atTop_nhds_zero_nat (25 : ℝ)).mono_left hl)
  refine le_of_tendsto_of_tendsto hlim hbound ?_
  filter_upwards [hev, hl (eventually_gt_atTop 0), hy.tendsto.eventually (lt_mem_nhds ha0),
    hP.omits] with n ⟨hXS, hlo, hhi, hXsub, hstep, hcard, hTn⟩ hn0 hyn hnS
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlo0 : 0 < leastPositive (S n) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_div] at hyn
    exact lt_irrefl 0 hyn
  rw [fivefoldBound_div _ _ _ _ hn', ← add_div]
  exact div_le_div_of_nonneg_right
    (fivefold_le hnS hXS hlo hhi hXsub hstep hcard hlo0 hTn) hn'.le

end Erdos361.A1
