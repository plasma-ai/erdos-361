module

public import Erdos361.UpperBound.Rows.Row16.R40Donor
public import Erdos361.UpperBound.Rows.Row16.R40TinyTrim
public import Erdos361.UpperBound.Rows.Row16.R40TinyRates
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tiny least periods in the R40 moving quarter row -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row16

open Certificates (NQ)

/-- The finite cap used on the sliver above the quarter cutoff. -/
theorem r40_pureRate_three : pureRate 3 = 10 / 29 := by
  have h : Certificates.Row16R40Rates.rate 3 = NQ.ofFrac 10 29 := rfl
  rw [pureRate, h]
  norm_num [NQ.val_ofFrac]

/-- The finite cap used for the constant-rate quarter trim. -/
theorem r40_pureRate_four : pureRate 4 = 3 / 11 := by
  have h : Certificates.Row16R40Rates.rate 4 = NQ.ofFrac 3 11 := rfl
  rw [pureRate, h]
  norm_num [NQ.val_ofFrac]

/-- Pointwise pure window bounds at all the arities used in a tiny cell.
There is a single eventual set of valid targets for every cutoff. -/
def R40TinyUniform {U : Ultrafilter ℕ} (S : ℕ → AddSubmonoid ℕ) (u : ℝ) : Prop :=
  ∀ᶠ n : ℕ in U, ∀ h T : ℕ, 3 ≤ h → h ≤ 15 → (T : ℝ) ≤ u * n →
    h * T + 1 ≤ n + leastPositive (S n) →
    ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) ≤
      pureRate h * (leastPositive (S n) : ℝ)

/-- The initial clip to the quarter loses at most the triple rate times the
physical sliver plus one actual period. -/
theorem r40_tiny_clip_quarter {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} (hP : StandingProfile U S P a) (hpos : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hs₀ : 1 / 4 ≤ s) (hs₁ : s ≤ u) (hu : 3 * u < 1) (ha : a ≤ 1 / 1000)
    (hfinite : R40TinyUniform (U := U) S u) :
    P s - P (1 / 4) ≤ (10 / 29) * (u - 1 / 4 + 1 / 1000) := by
  unfold R40TinyUniform at hfinite
  let x (n : ℕ) := leastPositive (S n)
  let T (n : ℕ) := ⌊s * n⌋₊
  let Q (n : ℕ) := ⌊(1 / 4 : ℝ) * n⌋₊
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hQ : Tendsto (fun n => (Q n : ℝ) / n) U (𝓝 (1 / 4)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num)))
  have hRight := ((hT.sub hQ).add hP.scale).const_mul (10 / 29 : ℝ)
  have hclip : P s - P (1 / 4) ≤ (10 / 29) * (s - 1 / 4 + a) := by
    apply le_of_tendsto_of_tendsto ((hP.tendsto s).sub (hP.tendsto (1 / 4))) hRight
    filter_upwards [hpos, hfinite] with n hn hf
    have hnx : 0 < x n := hn
    have hQT : Q n ≤ T n := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hs₀ (Nat.cast_nonneg _))
    have hTle : (T n : ℝ) ≤ u * n := (Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))).trans
      (mul_le_mul_of_nonneg_right hs₁ (Nat.cast_nonneg n))
    have hwc (W : ℕ) (hWT : W ≤ T n) : ((rowResidues (S n) (x n) W).card : ℝ) ≤ (10 / 29) * x n := by
      have hW : (W : ℝ) ≤ u * n := (Nat.cast_le.mpr hWT).trans hTle
      have hM : 3 * W ≤ n := by
        have hm : (3 : ℝ) * W ≤ n := by
          have ht := mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)
          linarith only [mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 3), ht]
        exact_mod_cast hm
      simpa only [r40_pureRate_three] using hf 3 W (by decide) (by decide) hW (by omega)
    have h := r40_clip_quarter_finite (Row2.leastPositive_mem hn) hnx hQT (by norm_num) hwc
    have hdiv := div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
    simpa only [prefixDensity, sub_div, add_div, Nat.cast_sub hQT, mul_div_assoc, T, Q, x] using hdiv
  have hU : s - 1 / 4 + a ≤ u - 1 / 4 + 1 / 1000 := by linarith only [hs₁, ha]
  exact hclip.trans (mul_le_mul_of_nonneg_left hU (by norm_num))

private theorem r40_trim_pointwise {S : AddSubmonoid ℕ} {n x j : ℕ} {u : ℝ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : 0 < n) (hu : 1 / 4 ≤ u)
    (hj : j * x ≤ ⌊(1 / 4 : ℝ) * n⌋₊)
    (hcap : ∀ h T : ℕ, 3 ≤ h → h ≤ 15 → (T : ℝ) ≤ u * n →
      h * T + 1 ≤ n + x → ((rowResidues S x T).card : ℝ) ≤ pureRate h * x) :
    let α := (x : ℝ) / n
    let w := ((j * x : ℕ) : ℝ) / n
    let Q := ⌊(1 / 4 : ℝ) * n⌋₊
    let d := ((semigroupPrefixCard S Q : ℝ) - semigroupPrefixCard S (Q - j * x)) / n
    d ≤ pureRate 4 * w ∧ d ≤ r40TinyPrimitive w + α * r40TinyGain w := by
  dsimp only
  let α := (x : ℝ) / n
  let w := ((j * x : ℕ) : ℝ) / n
  let Q := ⌊(1 / 4 : ℝ) * n⌋₊
  let d := ((semigroupPrefixCard S Q : ℝ) - semigroupPrefixCard S (Q - j * x)) / n
  let F (i : ℕ) := ((rowResidues S x (Q - i * x)).card : ℝ) / n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hQle : (Q : ℝ) ≤ (1 / 4 : ℝ) * n := Nat.floor_le (by positivity)
  have hw : w = (j : ℝ) * α := by simp [w, α, Nat.cast_mul, mul_div_assoc]
  have hD : d ≤ ∑ i ∈ Finset.range j, F i := by
    have htrim := div_le_div_of_nonneg_right (r40_trim_by_windows hxS hx Q j) hnR.le
    simpa only [d, F, Finset.sum_div] using htrim
  have hArity (h i : ℕ) (hi : i < j) (hh₄ : 4 ≤ h) (hh₁₅ : h ≤ 15)
      (hbudget : (h : ℝ) * (1 / 4 - (i : ℝ) * α) ≤ 1) : F i ≤ α * pureRate h := by
    let T := Q - i * x
    have hT : (T : ℝ) ≤ u * n :=
      ((Nat.cast_le.mpr (Nat.sub_le Q (i * x))).trans hQle).trans (mul_le_mul_of_nonneg_right hu hnR.le)
    have hix : i * x ≤ Q := (Nat.mul_le_mul_right x hi.le).trans hj
    have hcut : (T : ℝ) / n ≤ 1 / 4 - (i : ℝ) * α := by
      dsimp [T, α]
      rw [Nat.cast_sub hix, Nat.cast_mul, sub_div, mul_div_assoc]
      exact sub_le_sub_right ((div_le_iff₀ hnR).mpr hQle) _
    have hW := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg (α := ℝ) h)
    have hW₁ : (h : ℝ) * ((T : ℝ) / n) ≤ 1 := hW.trans hbudget
    have hWord : h * T ≤ n := by
      rw [← mul_div_assoc, div_le_iff₀ hnR, one_mul] at hW₁
      exact_mod_cast hW₁
    have hf := hcap h T (by omega) hh₁₅ hT (by omega)
    calc F i ≤ (pureRate h * x) / n := div_le_div_of_nonneg_right hf hnR.le
      _ = α * pureRate h := by dsimp [α]; ring
  change d ≤ pureRate 4 * w ∧ d ≤ r40TinyPrimitive w + α * r40TinyGain w
  constructor
  · have hsum : (∑ i ∈ Finset.range j, F i) ≤ ∑ _i ∈ Finset.range j, α * pureRate 4 := by
      refine Finset.sum_le_sum fun i hi => hArity 4 i (Finset.mem_range.mp hi) (by decide) (by decide) ?_
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hα
      norm_num
      linarith only [h]
    apply hD.trans (hsum.trans_eq (?_ : (∑ _i ∈ Finset.range j, α * pureRate 4) = _))
    rw [hw, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · have hsum : (∑ i ∈ Finset.range j, F i) ≤ ∑ i ∈ Finset.range j, α * r40TinyRate ((i : ℝ) * α) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨h, h₄, h₁₅, hB, heq⟩ := r40TinyRate_exists
        (show 0 ≤ (i : ℝ) * α from mul_nonneg (Nat.cast_nonneg _) hα)
      rw [heq]
      exact hArity h i (Finset.mem_range.mp hi) h₄ h₁₅ hB
    rw [hw]
    exact hD.trans (hsum.trans (r40_tiny_rectangles hα j))

/-- The genuine trimmed profile loses at most the checked tiny-period cost.
The proof allows the period count to diverge and the limiting minimum to vanish. -/
theorem r40_tiny_loss_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u w : ℝ} {j : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hpos : ∀ᶠ n in U, 0 < leastPositive (S n)) (hu : 1 / 4 ≤ u) (ha : a ≤ 1 / 1000)
    (hfinite : R40TinyUniform (U := U) S u)
    (hw : Tendsto (fun n => ((j n * leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 w))
    (hQ : ∀ᶠ n in U, j n * leastPositive (S n) ≤ ⌊(1 / 4 : ℝ) * n⌋₊)
    (hB : Tendsto (fun n : ℕ => ((⌊(1 / 4 : ℝ) * n⌋₊ - j n * leastPositive (S n) : ℕ) : ℝ) / n)
      U (𝓝 (1 / 4 - w))) :
    P (1 / 4) - P (1 / 4 - w) ≤ r40TinyLoss u w := by
  unfold R40TinyUniform at hfinite
  let Q (n : ℕ) := ⌊(1 / 4 : ℝ) * n⌋₊
  let B (n : ℕ) := Q n - j n * leastPositive (S n)
  let W (n : ℕ) : ℝ := ((j n * leastPositive (S n) : ℕ) : ℝ) / n
  have hleft := (hP.tendsto (1 / 4)).sub (Shared.profileAlongCutoffs U S P hP.toIsProfile B _ hB)
  have hc : ∀ᶠ n in U, let d := ((semigroupPrefixCard (S n) (Q n) : ℝ) -
      semigroupPrefixCard (S n) (B n)) / n
      d ≤ pureRate 4 * W n ∧ d ≤ r40TinyPrimitive (W n) +
        ((leastPositive (S n) : ℝ) / n) * r40TinyGain (W n) := by
    filter_upwards [hpos, hQ, hfinite, hP.le_atTop (eventually_gt_atTop 0)] with n hp hq hf hn
    exact r40_trim_pointwise (Row2.leastPositive_mem hp) hp hn hu hq hf
  by_cases hu₀ : u ≤ 6 / 23
  · rw [r40TinyLoss, ite_eq_left hu₀]
    apply le_of_tendsto_of_tendsto hleft (hw.const_mul (pureRate 4))
    exact hc.mono fun n hn => by
      simpa only [prefixDensity, Q, sub_div, W] using hn.1
  · rw [r40TinyLoss, ite_eq_right hu₀]
    have hR := (continuous_r40TinyPrimitive.continuousAt.tendsto.comp hw).add
      (hP.scale.mul_const (r40TinyGain w))
    have hd : P (1 / 4) - P (1 / 4 - w) ≤ r40TinyPrimitive w + a * r40TinyGain w := by
      apply le_of_tendsto_of_tendsto hleft hR
      filter_upwards [hc, r40TinyGain_eventually_le hw] with n hn hg
      have h := hn.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hg
        (show (0 : ℝ) ≤ (leastPositive (S n) : ℝ) / n by positivity)) (r40TinyPrimitive (W n)))
      simpa only [prefixDensity, Q, sub_div, W, Function.comp_apply] using h
    exact hd.trans (add_le_add_right (mul_le_mul_of_nonneg_right ha (r40TinyGain_nonneg w)) _)

private theorem donor_gates_le_period {a A p b z : ℝ} (ha : a ≤ A)
    (hg : R40DonorGates false A p b z) : R40DonorGates false a p b z := by
  refine ⟨hg.1, hg.2.1, fun d k hd hk hdk => ?_⟩
  rcases hg.2.2 d k hd hk hdk with h | ⟨h, hhk, hdiv, hl, hr⟩
  · exact Or.inl h
  have hA := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) d)
  refine Or.inr ⟨h, hhk, hdiv, hl, ?_⟩
  rcases hr with h | ⟨hh, hw⟩ | ⟨hh, hw | hw⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨hh, hA.trans_lt hw⟩)
  · exact Or.inr (Or.inr ⟨hh, Or.inl (hA.trans_lt hw)⟩)
  · exact Or.inr (Or.inr ⟨hh, Or.inr (hA.trans_lt hw)⟩)

/-- A certified tiny witness closes the R40 upper bound at every limiting least
scale from zero through one thousandth, given the eventual uniform pure caps
and the admitted positive-prefix cost used by the witness. -/
theorem r40_tiny_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u M p cost l w₁ : ℝ} {j₀ : ℕ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 1 / 4 ≤ s) (hs₁ : s ≤ u) (hu : 3 * u < 1) (ha : a ≤ 1 / 1000)
    (hfinite : R40TinyUniform (U := U) S u)
    (hp : 0 ≤ p) (hprefix : P p ≤ cost)
    (hl : 0 < l) (hlw : l ≤ w₁) (hw₁ : w₁ < 1 / 4)
    (hj₀ : j₀ = ⌊w₁ / (1 / 1000 : ℝ)⌋₊) (hJ : 0 < j₀)
    (hover : ((j₀ : ℝ) + 1) * l ≤ (j₀ : ℝ) * w₁)
    (hgates : ∀ w : ℝ, l ≤ w → w ≤ w₁ →
      R40DonorGates false (1 / 1000) p (1 / 4 - w)
        (M - cost - (10 / 29) * (u - 1 / 4 + 1 / 1000) - r40TinyLoss u w)) :
    P s ≤ M := by
  have ha₀ : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  have hx := hS.mono fun _ hn => hn.2
  obtain ⟨j, w, hwl, hwu, hw, hQ, hB⟩ :=
    r40_tiny_trim_cutoffs hP.le_atTop hP.scale hx ha₀ ha hl hlw hw₁ hj₀ hJ hover
  have h₁ := r40_tiny_clip_quarter hP hx hs₀ hs₁ hu ha hfinite
  have h₂ := r40_tiny_loss_bound hP hx (hs₀.trans hs₁) ha hfinite hw hQ hB
  have hg := donor_gates_le_period ha (hgates w hwl hwu)
  have hD : P (1 / 4 - w) - P p ≤
      M - cost - (10 / 29) * (u - 1 / 4 + 1 / 1000) - r40TinyLoss u w := by
    by_cases hb : p ≤ 1 / 4 - w
    · exact r40_donor_bound (retain := false) hP hS hp hb (fun h => Bool.noConfusion h) hg
    · have hmono := Shared.profile_monotone hP.toIsProfile (le_of_not_ge hb)
      linarith only [hmono, hg.1]
  linarith only [h₁, h₂, hD, hprefix]

end Erdos361.Row16
