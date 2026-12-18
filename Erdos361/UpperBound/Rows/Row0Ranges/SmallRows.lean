module

public import Erdos361.Certificates.SmallScale.Rows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row0Ranges.Fees
import Erdos361.UpperBound.Rows.Row0Ranges.WordRanks
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The rows of the small-scale cells

Take an actual
period `Y` of scale `y` in a cell `[l, r]` and the bin masses `m i = Z_y(7/30 - i y)`. The site
and monotone rows are the window bounds. A word of `h` slots through `t₁` and `k` through `t₂`
within its budget has an actual stabilizer quotient of order `e ∣ Y` (`pairWord_ranks`), and
each window counts its labels in periods of `e`, less the holes of its zero fiber
(`card_add_windowHoles_le`). At orders `e ≥ 144` the word takes at most `1 + (h + k - 2)/144`
periods. A smaller order is eventually a fixed order of the certificate's list, where the ranks
are at most `rankBound` and the holes at least the fee `gain` (`gainPair_le_holes`). Both are
at most `allowed` (`wordRow_le`). The full-period count needs two slots: a single slot instead
takes half a period, by two slots of the same window (`twoSlots`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0Ranges

open Certificates.SmallScale Shared

/-- The fee of a word at an order: `gain` at an order of the conductor table, else nothing. -/
def orderFee (u v y : ℚ) (h k e : ℕ) : ℚ :=
  match conductor e with
  | some c => gain u v y h k c
  | none => 0

/-- The normalized rank at an order is the rank less the fee, in periods of the order. -/
private theorem orderTerm_eq (u v y : ℚ) (h k I e : ℕ) :
    orderTerm u v y h k I e = ((rankBound e h k I : ℚ) - orderFee u v y h k e) / e := by
  unfold orderTerm orderFee
  cases conductor e <;> simp [sub_div]

/-- The ordinary rank at four and four slots is the rank less the fee, in periods of the
order. -/
private theorem literalTerm_eq (u v y : ℚ) (e : ℕ) :
    literalTerm u v y e =
      (((8 + 4 * ((e - 2 - fixedLabels e 4 4) / 4) : ℕ) : ℚ) - orderFee u v y 4 4 e) / e := by
  unfold literalTerm orderFee
  cases conductor e <;> rfl

/-- The facts of a word with `h` slots through `E` and `k` slots through `T` in a quotient of
order `e`, for the target `n` and the period `Y`: the order divides `Y` and not `n`, Kneser's
bound with the half-word reflection, the nesting of `min k I` short prefixes, the omitted
target, aperiodicity, and the window counts by labels with the holes of the zero fibers. -/
def WordFacts (S : AddSubmonoid ℕ) (n Y e h k I E T : ℕ) : Prop :=
  0 < e ∧ e ∣ Y ∧ ¬ e ∣ n ∧ 60060 ∣ n ∧
    h * (rowResidues S e E).card + k * (rowResidues S e T).card + 2 + fixedLabels e h k ≤
      e + h + k ∧
    min k I * ((rowResidues S e T).card - 1) + 1 ≤ (rowResidues S e E).card ∧
    (n : ZMod e) ∉ h • rowResidues S e E + k • rowResidues S e T ∧
    Aperiodic (h • rowResidues S e E + k • rowResidues S e T) ∧
    h * (rowResidues S Y E).card + k * (rowResidues S Y T).card +
        (h * windowHoles S Y e E 0 + k * windowHoles S Y e T 0) ≤
      (h * (rowResidues S e E).card + k * (rowResidues S e T).card) * (Y / e)

/-- **The orders of a word row**. A word of `h ≥ 1` slots through
`t₁` and `k` slots through `t₂`, with `h + k ≥ 2`, nested `min(k, I) t₂ ≤ t₁` and within its
budget `h t₁ + k t₂ < 1 + y`, has an actual stabilizer quotient of order at least `144` or
eventually a fixed order of the certificate's list, with the `WordFacts` there. A bound `M`
of its window masses follows from the full-period rate `1 + (h + k - 2)/144` and from each
fixed order. -/
theorem wordRow_reduce {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n) {Y : ℕ → ℕ} {y : ℝ}
    (hY : IsActualPeriod U S Y y) {h k I : ℕ} (hh : 1 ≤ h) (hhk : 2 ≤ h + k) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hnest : ((min k I : ℕ) : ℝ) * t₂ ≤ t₁)
    (hbudget : h * t₁ + k * t₂ < 1 + y) {M : ℝ}
    (hhigh : y * (1 + ((h : ℝ) + k - 2) / 144) ≤ M)
    (hfixed : ∀ e₀ ∈ orders,
      (∀ᶠ n : ℕ in U, WordFacts (S n) n (Y n) e₀ h k I ⌊t₁ * n⌋₊ ⌊t₂ * n⌋₊) →
        h * windowMass P y t₁ + k * windowMass P y t₂ ≤ M) :
    h * windowMass P y t₁ + k * windowMass P y t₂ ≤ M := by
  classical
  have hU := hP.le_atTop
  have hy : 0 < y := hY.pos
  -- Integer cutoffs below the heights.
  set T₁ : ℕ → ℕ := fun n => ⌊t₁ * n⌋₊ with hT₁def
  set T₂ : ℕ → ℕ := fun n => ⌊t₂ * n⌋₊ with hT₂def
  have hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t₁) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le ht₁))
  have hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 t₂) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le ht₂))
  have hm₁ := projectedPrefixLimit U S P Y y hP.toIsProfile hY T₁ t₁ hT₁
  have hm₂ := projectedPrefixLimit U S P Y y hP.toIsProfile hY T₂ t₂ hT₂
  -- The integer word fits its budget and nests like its heights.
  have hbud : ∀ᶠ n in U, h * T₁ n + k * T₂ n + 1 ≤ n + Y n := by
    have hlim : Tendsto (fun n => 1 + (Y n : ℝ) / n - 1 / n) U (𝓝 (1 + y)) := by
      have := (hY.tendsto.const_add 1).sub
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hU)
      rwa [sub_zero] at this
    filter_upwards [hlim.eventually (lt_mem_nhds hbudget), hU (eventually_gt_atTop 0)] with n
      hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h₁ : (h : ℝ) * T₁ n ≤ h * (t₁ * n) := mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg ht₁ (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    have h₂ : (k : ℝ) * T₂ n ≤ k * (t₂ * n) := mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg ht₂ (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    have hmul := mul_lt_mul_of_pos_right hn hn'
    have hexp : (1 + (Y n : ℝ) / n - 1 / n) * n = n + Y n - 1 := by
      rw [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne']
    rw [hexp] at hmul
    have : ((h * T₁ n + k * T₂ n + 1 : ℕ) : ℝ) < ((n + Y n : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this.le
  have hnestn (n : ℕ) : min k I * T₂ n ≤ T₁ n := by
    refine Nat.le_floor ?_
    rw [Nat.cast_mul]
    calc ((min k I : ℕ) : ℝ) * (T₂ n : ℝ) ≤ (min k I : ℕ) * (t₂ * n) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg ht₂ (Nat.cast_nonneg _)))
            (Nat.cast_nonneg _)
      _ = (min k I : ℕ) * t₂ * n := by ring
      _ ≤ t₁ * n := mul_le_mul_of_nonneg_right hnest (Nat.cast_nonneg _)
  -- The actual stabilizer quotient of the word.
  have hq (n : ℕ) (hYS : Y n ∈ S n) (hY0 : 0 < Y n) (hnS : n ∉ S n) (hev : Even n)
      (hb : h * T₁ n + k * T₂ n + 1 ≤ n + Y n) :=
    pairWord_ranks hYS hY0 hnS hev hh (hnestn n) hb
  choose! e he using hq
  have hYpos : ∀ᶠ n in U, 0 < Y n := by
    filter_upwards [hY.tendsto.eventually (lt_mem_nhds hy)] with n hn
    exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn
  have hfacts : ∀ᶠ n in U, WordFacts (S n) n (Y n) (e n) h k I (T₁ n) (T₂ n) := by
    filter_upwards [hY.mem, hYpos, hP.omits, hdiv, hbud] with n hYn hY0 hnS h60 hb
    have hev : Even n := even_iff_two_dvd.mpr (dvd_trans (by norm_num) h60)
    obtain ⟨he0, hey, hen, hkn, hnst, hmiss, hap⟩ := he n hYn hY0 hnS hev hb
    have h₁ := Nat.mul_le_mul_left h (card_add_windowHoles_le (T := T₁ n) hYn hY0 he0 hey)
    have h₂ := Nat.mul_le_mul_left k (card_add_windowHoles_le (T := T₂ n) hYn hY0 he0 hey)
    refine ⟨he0, hey, hen, h60, hkn, hnst, hmiss, hap, ?_⟩
    linarith
  by_cases hbig : ∀ᶠ n in U, 144 ≤ e n
  · -- Large orders: at most `1 + (h + k - 2)/144` periods.
    refine le_trans ?_ hhigh
    refine le_of_tendsto_of_tendsto ((hm₁.const_mul _).add (hm₂.const_mul _))
      (hY.tendsto.mul_const _) ?_
    filter_upwards [hfacts, hbig, hU (eventually_gt_atTop 0)] with n
      ⟨he0, _, _, _, hkn, _, _, _, hcnt⟩ hbign hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have he' : (144 : ℝ) ≤ e n := by exact_mod_cast hbign
    have hrank : (h : ℝ) * (rowResidues (S n) (e n) (T₁ n)).card +
        k * (rowResidues (S n) (e n) (T₂ n)).card + 2 ≤ e n + h + k := by
      exact_mod_cast (by omega : h * (rowResidues (S n) (e n) (T₁ n)).card +
        k * (rowResidues (S n) (e n) (T₂ n)).card + 2 ≤ e n + h + k)
    have hcount : (h : ℝ) * (rowResidues (S n) (Y n) (T₁ n)).card +
        k * (rowResidues (S n) (Y n) (T₂ n)).card ≤
        (h * (rowResidues (S n) (e n) (T₁ n)).card + k * (rowResidues (S n) (e n) (T₂ n)).card) *
          ((Y n : ℝ) / e n) := by
      have hnat : h * (rowResidues (S n) (Y n) (T₁ n)).card +
          k * (rowResidues (S n) (Y n) (T₂ n)).card ≤
          (h * (rowResidues (S n) (e n) (T₁ n)).card +
            k * (rowResidues (S n) (e n) (T₂ n)).card) * (Y n / e n) := by
        omega
      have hreal : ((h * (rowResidues (S n) (Y n) (T₁ n)).card +
          k * (rowResidues (S n) (Y n) (T₂ n)).card : ℕ) : ℝ) ≤
          (((h * (rowResidues (S n) (e n) (T₁ n)).card +
            k * (rowResidues (S n) (e n) (T₂ n)).card) * (Y n / e n) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      exact hreal.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity))
    have hq : (Y n : ℝ) / e n ≤ Y n / 144 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) he'
    have hcancel : (e n : ℝ) * (Y n / e n) = Y n := by
      have : (e n : ℝ) ≠ 0 := by positivity
      field_simp
    have hhk' : (0 : ℝ) ≤ h + k - 2 := by
      have : ((2 : ℕ) : ℝ) ≤ ((h + k : ℕ) : ℝ) := by exact_mod_cast hhk
      push_cast at this
      linarith
    have h₁ := mul_le_mul_of_nonneg_right hrank (by positivity : (0 : ℝ) ≤ Y n / e n)
    have h₂ := mul_le_mul_of_nonneg_left hq hhk'
    have hfinal : (h : ℝ) * (rowResidues (S n) (Y n) (T₁ n)).card +
        k * (rowResidues (S n) (Y n) (T₂ n)).card ≤ Y n * (1 + ((h : ℝ) + k - 2) / 144) := by
      linarith
    have := div_le_div_of_nonneg_right hfinal hn'.le
    convert this using 1 <;> ring
  -- A smaller order is eventually a fixed order `e₀` of the certificate's list.
  have hsmall : ∀ᶠ n in U, e n ≤ 143 :=
    (Ultrafilter.eventually_not.mpr hbig).mono fun n hn => by omega
  obtain ⟨e₀, -, hfix⟩ := boundedEventuallyConst U e 143 hsmall
  obtain ⟨n₀, ⟨⟨he0, -, hen₀, h60₀, -⟩, hfix₀⟩, hsmall₀⟩ := ((hfacts.and hfix).and hsmall).exists
  rw [hfix₀] at he0 hen₀ hsmall₀
  have hdvd : ¬ e₀ ∣ 60060 := fun hd => hen₀ (dvd_trans hd h60₀)
  have he₀8 : 8 ≤ e₀ := by
    by_contra hlt
    have hlt' : e₀ < 8 := by omega
    exact hdvd (by interval_cases e₀ <;> norm_num)
  have horders : e₀ ∈ orders := by
    simp only [orders, period, List.mem_filter, List.mem_range'_1]
    exact ⟨⟨he₀8, by omega⟩, decide_eq_true hdvd⟩
  refine hfixed e₀ horders ?_
  filter_upwards [hfacts, hfix] with n hn hen
  rw [hen] at hn
  exact hn

/-- **A word row at a fixed order**. Under strict excess on multiples of `60060`, a word with
the `WordFacts` at a fixed order `e₀` and weighted rank eventually at most `R` has window
masses at most `y (R - fee)/e₀`: each window counts its labels in periods of `e₀`, less the
holes of its zero fiber, and the holes pay the fee `orderFee` (`gainPair_le_holes`), for
heights `t₁ ≤ u`, `t₂ ≤ v` and a period `y ≥ l`. -/
theorem fixedOrder_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {h k I : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {u v l : ℚ} (hu : t₁ ≤ u)
    (hv : t₂ ≤ v) (hl : 0 < l) (hly : l ≤ y) {e₀ : ℕ}
    (hfacts : ∀ᶠ n : ℕ in U, WordFacts (S n) n (Y n) e₀ h k I ⌊t₁ * n⌋₊ ⌊t₂ * n⌋₊) {R : ℕ}
    (hR : ∀ᶠ n : ℕ in U, h * (rowResidues (S n) e₀ ⌊t₁ * n⌋₊).card +
      k * (rowResidues (S n) e₀ ⌊t₂ * n⌋₊).card ≤ R) :
    h * windowMass P y t₁ + k * windowMass P y t₂ ≤
      y * (((R : ℝ) - orderFee u v l h k e₀) / e₀) := by
  classical
  have hU := hP.le_atTop
  have hy : 0 < y := hY.pos
  set T₁ : ℕ → ℕ := fun n => ⌊t₁ * n⌋₊ with hT₁def
  set T₂ : ℕ → ℕ := fun n => ⌊t₂ * n⌋₊ with hT₂def
  have hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t₁) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le ht₁))
  have hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 t₂) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le ht₂))
  have hm₁ := projectedPrefixLimit U S P Y y hP.toIsProfile hY T₁ t₁ hT₁
  have hm₂ := projectedPrefixLimit U S P Y y hP.toIsProfile hY T₂ t₂ hT₂
  obtain ⟨n₀, he0, -⟩ := hfacts.exists
  have he₀ : (0 : ℝ) < e₀ := by exact_mod_cast he0
  have hey₀ : ∀ᶠ n in U, e₀ ∣ Y n := hfacts.mono fun n hn => hn.2.1
  -- The normalized holes of the two zero fibers.
  have hYle : ∀ᶠ n in U, (Y n : ℝ) / n ≤ y + 1 :=
    (hY.tendsto.eventually (gt_mem_nhds (by linarith : y < y + 1))).mono fun _ h => h.le
  have hholes (T : ℕ → ℕ) : ∃ ζ : ℝ, 0 ≤ ζ ∧
      Tendsto (fun n => (windowHoles (S n) (Y n) e₀ (T n) 0 : ℝ) / n) U (𝓝 ζ) := by
    obtain ⟨ζ, hζ0, -, hζ⟩ := boundedTendsto U
        (fun n => (windowHoles (S n) (Y n) e₀ (T n) 0 : ℝ) / n) 0 (y + 1) (by
      filter_upwards [hYle, hU (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      refine ⟨by positivity, le_trans (div_le_div_of_nonneg_right ?_ hn'.le) hn⟩
      have : windowHoles (S n) (Y n) e₀ (T n) 0 ≤ Y n :=
        (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
      exact_mod_cast this)
    exact ⟨ζ, hζ0, hζ⟩
  obtain ⟨ζ₁, hζ₁0, hζ₁⟩ := hholes T₁
  obtain ⟨ζ₂, hζ₂0, hζ₂⟩ := hholes T₂
  -- The counts of the word at the rank bound `R`.
  have hlim : h * windowMass P y t₁ + k * windowMass P y t₂ + (h * ζ₁ + k * ζ₂) ≤
      y * (R / e₀) := by
    refine le_of_tendsto_of_tendsto (((hm₁.const_mul _).add (hm₂.const_mul _)).add
      ((hζ₁.const_mul _).add (hζ₂.const_mul _))) (hY.tendsto.mul_const _) ?_
    filter_upwards [hfacts, hR, hU (eventually_gt_atTop 0)] with n
      ⟨_, hey, _, _, _, _, _, _, hcnt⟩ hRn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hreal : ((h * (rowResidues (S n) (Y n) (T₁ n)).card +
        k * (rowResidues (S n) (Y n) (T₂ n)).card +
        (h * windowHoles (S n) (Y n) e₀ (T₁ n) 0 + k * windowHoles (S n) (Y n) e₀ (T₂ n) 0) :
          ℕ) : ℝ) ≤ ((R * (Y n / e₀) : ℕ) : ℝ) := by
      exact_mod_cast hcnt.trans (Nat.mul_le_mul_right _ hRn)
    push_cast at hreal
    rw [Nat.cast_div hey he₀.ne'] at hreal
    have := div_le_div_of_nonneg_right hreal hn'.le
    convert this using 1 <;> ring
  -- The holes pay the fee of the order.
  have hfee : (orderFee u v l h k e₀ : ℝ) * (y / e₀) ≤ h * ζ₁ + k * ζ₂ := by
    unfold orderFee
    rcases hc : conductor e₀ with _ | c
    · dsimp only
      rw [Rat.cast_zero, zero_mul]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) h) hζ₁0
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hζ₂0
      linarith
    have hp := gainPair_le_holes hP hdiv hexcess hY he0 hey₀ hc hT₁ hT₂ hζ₁ hζ₂ hu hv hl hly
    have hp₁ := gainPair_le_holes hP hdiv hexcess hY he0 hey₀ hc hT₁ hT₁ hζ₁ hζ₁ hu hu hl hly
    have hp₂ := gainPair_le_holes hP hdiv hexcess hY he0 hey₀ hc hT₂ hT₂ hζ₂ hζ₂ hv hv hl hly
    have hg₁ : (gainOne u l c : ℝ) * (y / e₀) ≤ ζ₁ := by
      rw [gainOne_eq_half]
      push_cast
      linarith
    have hg₂ : (gainOne v l c : ℝ) * (y / e₀) ≤ ζ₂ := by
      rw [gainOne_eq_half]
      push_cast
      linarith
    have hφ : 0 ≤ y / e₀ := div_nonneg hy.le he₀.le
    have hh₁ := mul_le_mul_of_nonneg_left hg₁ (Nat.cast_nonneg (α := ℝ) h)
    have hk₂ := mul_le_mul_of_nonneg_left hg₂ (Nat.cast_nonneg (α := ℝ) k)
    dsimp only
    unfold gain
    split_ifs with hk0
    · subst hk0
      push_cast
      linarith
    · push_cast
      rw [max_mul_of_nonneg _ _ hφ]
      refine max_le (by linarith) ?_
      have := mul_le_mul_of_nonneg_left hp
        (le_min (Nat.cast_nonneg h) (Nat.cast_nonneg k) : (0 : ℝ) ≤ min (h : ℝ) k)
      have := mul_le_mul_of_nonneg_right (min_le_left (h : ℝ) k) hζ₁0
      have := mul_le_mul_of_nonneg_right (min_le_right (h : ℝ) k) hζ₂0
      linarith
  calc (h : ℝ) * windowMass P y t₁ + k * windowMass P y t₂
      ≤ y * (R / e₀) - (orderFee u v l h k e₀ : ℝ) * (y / e₀) := by linarith
    _ = y * (((R : ℝ) - orderFee u v l h k e₀) / e₀) := by ring

/-- **A word row**. Under strict excess on multiples of `60060`, a
word of `h ≥ 1` slots through `t₁ ≤ u` and `k` slots through `t₂ ≤ v`, with `h + k ≥ 2`, nested
`min(k, I) t₂ ≤ t₁` and within its budget `h t₁ + k t₂ < 1 + y`, has window masses at most
`allowed` periods at the actual period `y ≥ l`. -/
theorem wordRow_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {h k I : ℕ} (hh : 1 ≤ h) (hhk : 2 ≤ h + k) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hnest : ((min k I : ℕ) : ℝ) * t₂ ≤ t₁) (hbudget : h * t₁ + k * t₂ < 1 + y) {u v l : ℚ}
    (hu : t₁ ≤ u) (hv : t₂ ≤ v) (hl : 0 < l) (hly : l ≤ y) :
    h * windowMass P y t₁ + k * windowMass P y t₂ ≤ y * allowed u v l h k I := by
  have hy : 0 < y := hY.pos
  refine wordRow_reduce hP hdiv hY hh hhk ht₁ ht₂ hnest hbudget ?_ fun e₀ horders hfacts => ?_
  · -- Large orders: at most `1 + (h + k - 2)/144` periods.
    have hcap : ((1 + ((h : ℚ) + k - 2) / 144 : ℚ) : ℝ) ≤ allowed u v l h k I :=
      (Rat.cast_le (K := ℝ)).mpr (high_le_allowed u v l h k I)
    push_cast at hcap
    exact mul_le_mul_of_nonneg_left hcap hy.le
  obtain ⟨n₀, -, -, hen₀, h60₀, -⟩ := hfacts.exists
  have hdvd : ¬ e₀ ∣ 60060 := fun hd => hen₀ (dvd_trans hd h60₀)
  -- The ranks at the fixed order, and the certificate's normalized rank there.
  obtain ⟨R, hR, hterm⟩ : ∃ R : ℕ, (∀ᶠ n in U, h * (rowResidues (S n) e₀ ⌊t₁ * n⌋₊).card +
      k * (rowResidues (S n) e₀ ⌊t₂ * n⌋₊).card ≤ R) ∧
      ((R : ℚ) - orderFee u v l h k e₀) / e₀ ≤ allowed u v l h k I := by
    by_cases hlit : h = 4 ∧ k = 4 ∧ e₀ ∈ literalOrders
    · obtain ⟨rfl, rfl, hlitE⟩ := hlit
      refine ⟨_, ?_, (literalTerm_eq u v l e₀).symm.le.trans
        (literalTerm_le_allowed hlitE (by simpa [period] using hdvd))⟩
      filter_upwards [hfacts] with n ⟨_, _, _, _, hkn, _⟩
      exact ranks_le_literalRank hkn
    · refine ⟨rankBound e₀ h k I, ?_,
        (orderTerm_eq u v l h k I e₀).symm.le.trans (orderTerm_le_allowed horders)⟩
      filter_upwards [hfacts] with n ⟨_, _, _, _, hkn, hnst, _⟩
      exact ranks_le_rankBound hh (Finset.card_pos.mpr ⟨0, zero_mem_rowResidues _ _ _⟩) hkn
        hnst hlit
  have hlim := fixedOrder_le hP hdiv hexcess hY ht₁ ht₂ hu hv hl hly hfacts hR
  have hterm' := (Rat.cast_le (K := ℝ)).mpr hterm
  push_cast at hterm'
  exact hlim.trans (mul_le_mul_of_nonneg_left hterm' hy.le)

/-- **The rows of a small-scale cell**. Under strict excess on multiples
of `60060`, the bin masses `m i = Z_y(7/30 - i y)` of an actual period `y` in a cell `[l, r]`
with `(⌈S/l⌉ - 1) r ≤ S` satisfy every admissible row of the cell. -/
theorem smallScale_rowsHold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 ≤ a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {l r : ℚ} (hl : 0 < l) (hly : (l : ℝ) ≤ y) (hyr : y ≤ r)
    (hbins : ((binCount l - 1 : ℕ) : ℚ) * r ≤ anchor) :
    RowsHold l r (fun i => windowMass P y (7 / 30 - i * y)) := by
  obtain ⟨hmono, hlip, hbnd⟩ := windowMassBounds (U : Filter ℕ) S P Y y hP.toIsProfile hY
  have hy : 0 < y := hY.pos
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hbins' : ((binCount l - 1 : ℕ) : ℝ) * r ≤ 7 / 30 := by
    have := (Rat.cast_le (K := ℝ)).mpr hbins
    push_cast [anchor] at this
    exact this
  -- The heights inside the cell are nonnegative and at most their values at `l`.
  have hheight (i : ℕ) (hi : i < binCount l) :
      0 ≤ 7 / 30 - (i : ℝ) * y ∧ 7 / 30 - (i : ℝ) * y ≤ (height l i : ℝ) := by
    have hi' : (i : ℝ) ≤ ((binCount l - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i ≤ binCount l - 1)
    have h₁ := mul_le_mul_of_nonneg_left hyr (Nat.cast_nonneg (α := ℝ) i)
    have h₂ := mul_le_mul_of_nonneg_right hi' hr0
    have h₃ := mul_le_mul_of_nonneg_left hly (Nat.cast_nonneg (α := ℝ) i)
    refine ⟨by linarith, ?_⟩
    simp only [height, anchor]
    push_cast
    linarith
  -- A window holds at most its height.
  have hZ0 : windowMass P y 0 = 0 := by
    unfold windowMass
    rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale 0 ha,
      profileZeroBelowScale U S P a hP.toIsProfile hP.scale (0 - y) (by linarith), sub_zero]
  have hZle (t : ℝ) (ht : 0 ≤ t) : windowMass P y t ≤ t := by
    have := hlip 0 t ht
    rw [hZ0] at this
    linarith
  intro row hrow
  cases row with
  | site i =>
    obtain ⟨h0, hle⟩ := hheight i hrow
    simp only [Row.value, Row.bound]
    push_cast
    exact le_min ((hbnd _).2.trans hyr) ((hZle _ h0).trans hle)
  | mono i =>
    simp only [Row.value, Row.bound, Rat.cast_zero]
    refine sub_nonpos.mpr (hmono ?_)
    push_cast
    linarith
  | pure i h =>
    obtain ⟨hi, hh, hbud⟩ := hrow
    obtain ⟨h0, hle⟩ := hheight i hi
    simp only [Row.value, Row.bound]
    have hA := high_le_allowed (height l i) 0 l h 0 0
    simp only [Nat.cast_zero, add_zero] at hA
    rcases eq_or_lt_of_le hh with rfl | hh2
    · -- One slot: two slots of the same window take at most one period.
      have h2 := twoSlots (U : Filter ℕ) S P a Y y hP hY _ _ h0 h0
        (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hy.le])
      have hA' : (143 / 144 : ℝ) ≤ allowed (height l i) 0 l 1 0 0 := by
        have h' : (143 / 144 : ℚ) ≤ allowed (height l i) 0 l 1 0 0 := by
          norm_num at hA
          linarith
        have := (Rat.cast_le (K := ℝ)).mpr h'
        push_cast at this
        exact this
      have := mul_le_mul_of_nonneg_left hA' hr0
      push_cast
      linarith
    · have h2 : 2 ≤ h := hh2
      have hA0 : (0 : ℝ) ≤ allowed (height l i) 0 l h 0 0 := by
        have h2' : (2 : ℚ) ≤ h := by exact_mod_cast h2
        have : (0 : ℚ) ≤ allowed (height l i) 0 l h 0 0 := le_trans (by linarith) hA
        exact_mod_cast this
      have hw := wordRow_le (k := 0) (I := 0) (t₂ := 0) (v := 0) hP hdiv hexcess hY hh
        (by omega) h0 le_rfl (by simpa using h0) (by
          have hb : (h : ℝ) * height l i < 1 + l := by exact_mod_cast hbud
          have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) h)
          push_cast
          linarith) hle (by simp) hl hly
      simp only [Nat.cast_zero, zero_mul, add_zero] at hw
      have := mul_le_mul_of_nonneg_right hyr hA0
      push_cast
      rw [le_div_iff₀ (by exact_mod_cast hh)]
      linarith
  | pair i j h k =>
    obtain ⟨hij, hj, hh, hk, hbud⟩ := hrow
    obtain ⟨hi0, hile⟩ := hheight i (by omega)
    obtain ⟨hj0, hjle⟩ := hheight j hj
    simp only [Row.value, Row.bound]
    -- The short prefix nests `min(k, I)` times in the long one.
    have hnest : ((min k (inclusion l r i j) : ℕ) : ℝ) * (7 / 30 - j * y) ≤ 7 / 30 - i * y := by
      have hji : (7 / 30 : ℝ) - j * y ≤ 7 / 30 - i * y := by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij.le
        nlinarith
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hj0).trans ?_
      unfold inclusion
      rcases le_total ⌊(anchor - i * r) / height l j⌋₊ 1 with hF | hF
      · rw [max_eq_left hF, Nat.cast_one, one_mul]
        exact hji
      rw [max_eq_right hF]
      set F := ⌊(anchor - i * r) / height l j⌋₊ with hFdef
      have hq : (1 : ℚ) ≤ (anchor - i * r) / height l j := Nat.floor_pos.mp hF
      have hhj0 : (0 : ℚ) ≤ height l j := by exact_mod_cast hj0.trans hjle
      have hhj : 0 < height l j := lt_of_le_of_ne hhj0 fun h0 => by
        rw [← h0, div_zero] at hq
        norm_num at hq
      have hFq : (F : ℚ) * height l j ≤ anchor - i * r :=
        calc (F : ℚ) * height l j ≤ (anchor - i * r) / height l j * height l j :=
              mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) hhj.le
          _ = anchor - i * r := div_mul_cancel₀ _ hhj.ne'
      have hFqR := (Rat.cast_le (K := ℝ)).mpr hFq
      push_cast [anchor] at hFqR
      have := mul_le_mul_of_nonneg_left hjle (Nat.cast_nonneg (α := ℝ) F)
      have := mul_le_mul_of_nonneg_left hyr (Nat.cast_nonneg (α := ℝ) i)
      linarith
    have hbud' : (h : ℝ) * (7 / 30 - i * y) + k * (7 / 30 - j * y) < 1 + y := by
      have hb : (h : ℝ) * height l i + k * height l j < 1 + l := by exact_mod_cast hbud
      have := mul_le_mul_of_nonneg_left hile (Nat.cast_nonneg (α := ℝ) h)
      have := mul_le_mul_of_nonneg_left hjle (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have hw := wordRow_le hP hdiv hexcess hY hh (by omega) hi0 hj0 hnest hbud' hile hjle hl hly
    have hA0 : (0 : ℝ) ≤ allowed (height l i) (height l j) l h k (inclusion l r i j) := by
      have hA := high_le_allowed (height l i) (height l j) l h k (inclusion l r i j)
      have hh' : (1 : ℚ) ≤ h := by exact_mod_cast hh
      have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
      have : (0 : ℚ) ≤ allowed (height l i) (height l j) l h k (inclusion l r i j) :=
        le_trans (by linarith) hA
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hyr hA0
    push_cast
    linarith

end Erdos361.Row0Ranges
