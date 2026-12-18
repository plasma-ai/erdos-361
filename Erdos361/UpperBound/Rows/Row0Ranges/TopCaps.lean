module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A11.Floor
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0.HallMixedRanks
import Erdos361.UpperBound.Rows.Row0Ranges.Quotients
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Top-window caps of row 0

Let `s = 7/30`, let `x` be the least positive member, of
scale `a`, and let `m₀ = P s - P (s - a)` be the mass of the top window. Under strict excess the
fourfold word at `⌊s n⌋` has a quotient of order `e ≥ 64` (A11), where the reflected double
leaves at most `(e + 1)/4` labels, so `m₀ ≤ 33 a / 130` (`topCap_weak`).

From `a ≥ 31/650` the cap improves to `a/4` (`topCap_quarter`). A growing order gives it
directly. At a fixed order `e`, the labels of the full prefix pack the mass above
`t = a + 1/16` at rate `65/256`. If `m₀ > a/4`, the word of four full slots and one slot
through `t` has full rank above a quarter of its order `f ≥ 64`, so Kneser leaves its short slot
at most two labels and the mass through `t` at most `(t - a)/32`. Then
`P s ≤ 1/512 + 65 (41/240 - a)/256 < 1/30`. The margin at `31/650` is `7/61440`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0Ranges

open Shared

/-- Four copies of a set are its double of the double. -/
private theorem four_nsmul_eq {G : Type} [AddCommGroup G] [DecidableEq G] (C : Finset G) :
    (4 : ℕ) • C = (C + C) + (C + C) := by
  change (2 + 2 : ℕ) • C = _
  rw [add_nsmul, two_nsmul]

/-- The fourfold word at the full prefix: eventually its quotient has order `e ≥ 64`, at most
`(e + 1)/4` labels and at most that share of each period of the least member. -/
private theorem fourfold_quotient {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n : ℕ in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (ha : 1 / 250 ≤ a)
    (has : a ≤ 7 / 30) (hexcess : 1 / 30 < P (7 / 30)) :
    ∃ e : ℕ → ℕ, ∀ᶠ n : ℕ in U, 64 ≤ e n ∧ e n ∣ leastPositive (S n) ∧
      4 * (rowResidues (S n) (e n) ⌊(7 / 30 : ℝ) * n⌋₊).card ≤ e n + 1 ∧
      (rowResidues (S n) (leastPositive (S n)) ⌊(7 / 30 : ℝ) * n⌋₊).card * e n ≤
        (rowResidues (S n) (e n) ⌊(7 / 30 : ℝ) * n⌋₊).card * leastPositive (S n) := by
  have hU := hP.le_atTop
  set x : ℕ → ℕ := fun n => leastPositive (S n) with hx
  have hY : IsActualPeriod U S x a := leastPositive_actualPeriod hP (by linarith)
  set E : ℕ → ℕ := fun n => ⌊(7 / 30 : ℝ) * n⌋₊ with hEdef
  have hEle (n : ℕ) : (E n : ℝ) ≤ 7 / 30 * n := Nat.floor_le (by positivity)
  have hq₄ (n : ℕ) (hxS : x n ∈ S n) (hx0 : 0 < x n) (hnS : n ∉ S n)
      (hb : 4 * E n + 0 * E n + 1 ≤ n + x n) := word_quotient hxS hx0 hnS (by norm_num) hb
  choose! e he using hq₄
  have hgood₄ : ∀ᶠ n in U, x n ∈ S n ∧ 0 < x n ∧ n ∉ S n ∧ 4 * E n + 0 * E n + 1 ≤ n + x n ∧
      60060 ∣ n := by
    filter_upwards [hY.mem, hS, hP.omits, hU (eventually_ge_atTop 15)] with n hxn hSn hnS hn15
    refine ⟨hxn, hSn.2, hnS, ?_, hSn.1⟩
    have h15 : (15 : ℝ) ≤ n := by exact_mod_cast hn15
    have : ((4 * E n + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith [hEle n]
    have : 4 * E n + 1 ≤ n := by exact_mod_cast this
    omega
  -- A11: the order is eventually at least `64`.
  have h64 : ∀ᶠ n in U, 64 ≤ e n := by
    refine A11.fourFull_order_floor_eventually A11.fourFullWidthBound_row0 hP
      (hS.mono fun _ h => h.1) ha has hY (by linarith) hexcess ?_
    filter_upwards [hgood₄] with n ⟨hxn, hx0, hnS, hb, _⟩
    obtain ⟨he0, hex, hap, hmiss, -⟩ := he n hxn hx0 hnS hb
    rw [zero_nsmul, add_zero, four_nsmul_eq] at hap hmiss
    exact ⟨he0, hex, hmiss, hap⟩
  refine ⟨e, ?_⟩
  filter_upwards [hgood₄, h64] with n ⟨hxn, hx0, hnS, hb, h60⟩ h64n
  obtain ⟨he0, hex, hap, hmiss, -, hc₀, -⟩ := he n hxn hx0 hnS hb
  have : NeZero (e n) := ⟨he0.ne'⟩
  have hrefl := (Row0.mixed_ranks (even_iff_two_dvd.mpr (dvd_trans (by norm_num) h60))
    (zero_mem_rowResidues _ _ _) subset_rfl hap hmiss).2.2.2.1
  have hr : 4 * (rowResidues (S n) (e n) (E n)).card ≤ e n + 1 := by omega
  exact ⟨h64n, hex, hr, hc₀ (by norm_num)⟩

/-- **The weak top cap**. Under strict excess on multiples of `60060`, with
the least positive member of scale `a ∈ [1/250, 7/30]`, the top window holds at most
`33 a / 130`. -/
theorem topCap_weak {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n : ℕ in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 1 / 250 ≤ a) (has : a ≤ 7 / 30) (hexcess : 1 / 30 < P (7 / 30)) :
    windowMass P a (7 / 30) ≤ 33 / 130 * a := by
  have hU := hP.le_atTop
  set x : ℕ → ℕ := fun n => leastPositive (S n) with hx
  have hY : IsActualPeriod U S x a := leastPositive_actualPeriod hP (by linarith)
  set E : ℕ → ℕ := fun n => ⌊(7 / 30 : ℝ) * n⌋₊ with hEdef
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (7 / 30)) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hm₀ := projectedPrefixLimit U S P x a hP.toIsProfile hY E (7 / 30) hE
  obtain ⟨e, he⟩ := fourfold_quotient hP hS ha has hexcess
  refine le_of_tendsto_of_tendsto hm₀ (hY.tendsto.const_mul (33 / 130)) ?_
  filter_upwards [he, hU (eventually_gt_atTop 0)] with n ⟨h64n, _, hr, hc⟩ hn0
  have hr : 4 * (rowResidues (S n) (e n) (E n)).card ≤ e n + 1 := hr
  have hc : (rowResidues (S n) (x n) (E n)).card * e n ≤
      (rowResidues (S n) (e n) (E n)).card * x n := hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h130 : 130 * (rowResidues (S n) (e n) (E n)).card ≤ 33 * e n := by omega
  have hk : 130 * (rowResidues (S n) (x n) (E n)).card * e n ≤ 33 * x n * e n :=
    calc 130 * (rowResidues (S n) (x n) (E n)).card * e n
        = 130 * ((rowResidues (S n) (x n) (E n)).card * e n) := by ring
      _ ≤ 130 * ((rowResidues (S n) (e n) (E n)).card * x n) := Nat.mul_le_mul_left _ hc
      _ = 130 * (rowResidues (S n) (e n) (E n)).card * x n := by ring
      _ ≤ 33 * e n * x n := Nat.mul_le_mul_right _ h130
      _ = 33 * x n * e n := by ring
  have hk' : ((130 * (rowResidues (S n) (x n) (E n)).card : ℕ) : ℝ) ≤ ((33 * x n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_mul_le_mul_right hk (by omega))
  push_cast at hk'
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hn']
  linarith

/-- **The quarter top cap**. Under strict excess on multiples of `60060`, with the least
positive member of scale `a ∈ [31/650, 41/240]`, the top window holds at most `a/4`. -/
theorem topCap_quarter {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n : ℕ in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 31 / 650 ≤ a) (has : a ≤ 41 / 240) (hexcess : 1 / 30 < P (7 / 30)) :
    windowMass P a (7 / 30) ≤ a / 4 := by
  classical
  have hU := hP.le_atTop
  have ha0 : 0 < a := by linarith
  set x : ℕ → ℕ := fun n => leastPositive (S n) with hx
  have hY : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha0
  set E : ℕ → ℕ := fun n => ⌊(7 / 30 : ℝ) * n⌋₊ with hEdef
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (7 / 30)) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hEle (n : ℕ) : (E n : ℝ) ≤ 7 / 30 * n := Nat.floor_le (by positivity)
  have hm₀ := projectedPrefixLimit U S P x a hP.toIsProfile hY E (7 / 30) hE
  obtain ⟨e, he⟩ := fourfold_quotient hP hS (by linarith) (by linarith) hexcess
  by_contra hm
  push Not at hm
  -- A growing order gives the cap.
  by_cases hbdd : ∃ M : ℕ, ∀ᶠ n in U, e n ≤ M
  swap
  · push Not at hbdd
    have hM (M : ℕ) (hM0 : 0 < M) : windowMass P a (7 / 30) ≤ a * ((1 + 1 / M) / 4) := by
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
      refine le_of_tendsto_of_tendsto hm₀ (hY.tendsto.mul_const _) ?_
      filter_upwards [he, hbdd M, hU (eventually_gt_atTop 0)] with n ⟨_, _, hr, hc⟩ hMn hn0
      have hr : 4 * (rowResidues (S n) (e n) (E n)).card ≤ e n + 1 := hr
      have hc : (rowResidues (S n) (x n) (E n)).card * e n ≤
          (rowResidues (S n) (e n) (E n)).card * x n := hc
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hMe : (M : ℝ) ≤ e n := by exact_mod_cast hMn.le
      have he' : (0 : ℝ) < e n := by linarith
      have hc' : ((rowResidues (S n) (x n) (E n)).card : ℝ) * e n ≤
          (rowResidues (S n) (e n) (E n)).card * x n := by exact_mod_cast hc
      have hr' : 4 * ((rowResidues (S n) (e n) (E n)).card : ℝ) ≤ e n + 1 := by
        exact_mod_cast hr
      have hx' : (0 : ℝ) ≤ x n := Nat.cast_nonneg _
      have h₁ := mul_le_mul_of_nonneg_right hr' hx'
      have h₃ : 4 * ((rowResidues (S n) (x n) (E n)).card : ℝ) - x n ≤ x n / e n := by
        rw [le_div_iff₀ he']
        linarith
      have h₄ : (x n : ℝ) / e n ≤ x n / M := div_le_div_of_nonneg_left hx' hM' hMe
      have hrhs : (x n : ℝ) / n * ((1 + 1 / M) / 4) = (x n + x n / M) / 4 / n := by ring
      rw [hrhs, div_le_div_iff_of_pos_right hn']
      linarith
    have hlim : windowMass P a (7 / 30) ≤ a / 4 := by
      refine ge_of_tendsto (f := fun M : ℕ => a * ((1 + 1 / (M : ℝ)) / 4)) ?_
        ((eventually_gt_atTop 0).mono fun M hM0 => hM M hM0)
      convert (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1).div_const
        4).const_mul a using 2
      ring
    linarith
  -- A fixed order `e₀ ≥ 64`.
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨e₀, -, hfix⟩ := boundedEventuallyConst U e M hM
  obtain ⟨n₀, ⟨h64₀, -⟩, hfix₀⟩ := (he.and hfix).exists
  rw [hfix₀] at h64₀
  have he₀ : (0 : ℝ) < e₀ := by exact_mod_cast (show 0 < e₀ by omega)
  -- The slot through `t = a + 1/16`.
  set t : ℝ := a + 1 / 16 with htdef
  set T : ℕ → ℕ := fun n => ⌊t * n⌋₊ with hTdef
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hTle (n : ℕ) : (T n : ℝ) ≤ t * n := Nat.floor_le (by positivity)
  have hTE (n : ℕ) : T n ≤ E n := Nat.floor_le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  -- Above `t`, the fixed labels of the full prefix pack at rate `65/256`.
  have htop : P (7 / 30) ≤ P t + 65 / 256 * (7 / 30 - t) := by
    have hlim : Tendsto (fun n => ((semigroupPrefixCard (S n) (T n) : ℝ) +
        65 / 256 * ((E n : ℝ) - T n) + (e₀ + 1) / 4) / n) U
        (𝓝 (P t + 65 / 256 * (7 / 30 - t))) := by
      have h := ((profileAlongCutoffs U S P hP.toIsProfile T t hT).add
        ((hE.sub hT).const_mul (65 / 256))).add
        ((tendsto_const_div_atTop_nhds_zero_nat (((e₀ : ℝ) + 1) / 4)).mono_left hU)
      rw [add_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      ring
    refine le_of_tendsto_of_tendsto (profileAlongCutoffs U S P hP.toIsProfile E _ hE) hlim ?_
    filter_upwards [he, hfix, hU (eventually_gt_atTop 0)] with n ⟨_, _, hr, _⟩ hen hn0
    have hr : 4 * (rowResidues (S n) (e n) (E n)).card ≤ e n + 1 := hr
    rw [hen] at hr
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    set X := (Anchors.prefixMembers (S n) (E n)).filter (fun z => T n < z) with hXdef
    have hsplit : Anchors.prefixMembers (S n) (E n) ⊆ Anchors.prefixMembers (S n) (T n) ∪ X := by
      intro z hz
      obtain ⟨⟨hz1, hzE⟩, hzS⟩ := Anchors.mem_prefixMembers.mp hz
      rcases le_or_gt z (T n) with hzT | hzT
      · exact Finset.mem_union_left _ (Anchors.mem_prefixMembers.mpr ⟨⟨hz1, hzT⟩, hzS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hzT⟩)
    have hXsub : X ⊆ Finset.Icc (T n + 1) (E n) := by
      intro z hz
      obtain ⟨hzm, hzT⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_Icc.mpr ⟨hzT, (Anchors.mem_prefixMembers.mp hzm).1.2⟩
    have hXlabels : ∀ z ∈ X, (z : ZMod e₀) ∈ rowResidues (S n) e₀ (E n) := fun z hz => by
      obtain ⟨hzm, -⟩ := Finset.mem_filter.mp hz
      exact natCast_mem_rowResidues (Anchors.mem_prefixMembers.mp hzm).2
        (Anchors.mem_prefixMembers.mp hzm).1.2
    have hX := card_le_card_labels_mul hXsub hXlabels (zero_mem_rowResidues _ _ _)
    have hcount := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    rw [Anchors.card_prefixMembers, Anchors.card_prefixMembers] at hcount
    -- The labels pack at rate `65/256` with at most `(e₀ + 1)/4` labels.
    have hrate : 256 * (rowResidues (S n) e₀ (E n)).card ≤ 65 * e₀ := by omega
    have hrate' : 256 * ((rowResidues (S n) e₀ (E n)).card : ℝ) ≤ 65 * e₀ := by
      exact_mod_cast hrate
    have hr' : 4 * ((rowResidues (S n) e₀ (E n)).card : ℝ) ≤ e₀ + 1 := by exact_mod_cast hr
    have hq : (((E n - (T n + 1)) / e₀ : ℕ) : ℝ) ≤ ((E n : ℝ) - T n) / e₀ := by
      refine Nat.cast_div_le.trans (div_le_div_of_nonneg_right ?_ he₀.le)
      rw [← Nat.cast_sub (hTE n)]
      exact_mod_cast (by omega : E n - (T n + 1) ≤ E n - T n)
    have hgap : (0 : ℝ) ≤ (E n : ℝ) - T n := by
      have := hTE n
      rw [sub_nonneg]
      exact_mod_cast this
    have hpack : ((rowResidues (S n) e₀ (E n)).card : ℝ) * (((E n : ℝ) - T n) / e₀) ≤
        65 / 256 * ((E n : ℝ) - T n) := by
      rw [mul_div_assoc', div_le_iff₀ he₀]
      nlinarith [mul_le_mul_of_nonneg_right hrate' hgap]
    have hreal : (semigroupPrefixCard (S n) (E n) : ℝ) ≤ semigroupPrefixCard (S n) (T n) +
        (rowResidues (S n) e₀ (E n)).card * ((((E n - (T n + 1)) / e₀ : ℕ) : ℝ) + 1) := by
      exact_mod_cast hcount.trans (Nat.add_le_add_left hX _)
    rw [div_le_div_iff_of_pos_right hn']
    linarith [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ)
      (rowResidues (S n) e₀ (E n)).card)]
  -- If `m₀ > a/4`, the five-slot word leaves at most two labels through `t`.
  have hbud : ∀ᶠ n in U, 4 * E n + 1 * T n + 1 ≤ n + x n := by
    have hlim : Tendsto (fun n => 1 + (x n : ℝ) / n - 1 / n) U (𝓝 (1 + a)) := by
      have := (hY.tendsto.const_add 1).sub
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hU)
      rwa [sub_zero] at this
    filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : 4 * (7 / 30) + t < 1 + a)),
      hU (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hmul := mul_lt_mul_of_pos_right hn hn'
    have hexp : (1 + (x n : ℝ) / n - 1 / n) * n = n + x n - 1 := by
      rw [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne']
    rw [hexp] at hmul
    have : ((4 * E n + 1 * T n + 1 : ℕ) : ℝ) < ((n + x n : ℕ) : ℝ) := by
      push_cast
      linarith [hEle n, hTle n]
    exact_mod_cast this.le
  have hq₅ (n : ℕ) (hxS : x n ∈ S n) (hx0 : 0 < x n) (hnS : n ∉ S n)
      (hb : 4 * E n + 1 * T n + 1 ≤ n + x n) := word_quotient hxS hx0 hnS (by norm_num) hb
  choose! f hf using hq₅
  have hgood : ∀ᶠ n in U, x n ∈ S n ∧ 0 < x n ∧ n ∉ S n ∧ 4 * E n + 1 * T n + 1 ≤ n + x n := by
    filter_upwards [hY.mem, hS, hP.omits, hbud] with n hxn hSn hnS hb
    exact ⟨hxn, hSn.2, hnS, hb⟩
  have h64 : ∀ᶠ n in U, 64 ≤ f n := by
    refine A11.fourFull_order_floor_eventually A11.fourFullWidthBound_row0 hP
      (hS.mono fun _ h => h.1) (by linarith) (by linarith) hY (by linarith) hexcess ?_
    filter_upwards [hgood] with n ⟨hxn, hx0, hnS, hb⟩
    obtain ⟨hf0, hfx, hap, hmiss, -⟩ := hf n hxn hx0 hnS hb
    rw [four_nsmul_eq] at hap hmiss
    refine ⟨hf0, hfx, fun h => hmiss ?_, Shared.Aperiodic.of_add hap⟩
    exact Finset.mem_add.mpr ⟨_, h, 0, by simpa using zero_mem_rowResidues _ _ _, add_zero _⟩
  have hheavy : ∀ᶠ n in U, x n < 4 * (rowResidues (S n) (x n) (E n)).card := by
    have hlim := (hm₀.const_mul 4).sub hY.tendsto
    filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : (0 : ℝ) <
      4 * windowMass P a (7 / 30) - a)), hU (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [mul_div_assoc', ← sub_div, lt_div_iff₀ hn', zero_mul, sub_pos] at hn
    exact_mod_cast hn
  have hshort : P t ≤ (t - a) / 32 := by
    have hlim : Tendsto (fun n => ((T n : ℝ) / n - (x n : ℝ) / n) / 32 + 2 / (n : ℝ)) U
        (𝓝 ((t - a) / 32)) := by
      have := ((hT.sub hY.tendsto).div_const 32).add
        ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mono_left hU)
      rwa [add_zero] at this
    refine le_of_tendsto_of_tendsto (profileAlongCutoffs U S P hP.toIsProfile T t hT) hlim ?_
    have hxT : ∀ᶠ n in U, x n ≤ T n := by
      filter_upwards [(hT.sub hY.tendsto).eventually (lt_mem_nhds (by linarith : (0 : ℝ) <
        t - a)), hU (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [← sub_div, lt_div_iff₀ hn', zero_mul, sub_pos] at hn
      exact_mod_cast hn.le
    filter_upwards [hgood, h64, hheavy, hxT, hU (eventually_gt_atTop 0)] with n
      ⟨hxn, hx0, hnS, hb⟩ h64n hheavyn hxTn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    obtain ⟨hf0, -, -, -, hrank, hcE, -⟩ := hf n hxn hx0 hnS hb
    have hcE' := hcE (by norm_num)
    -- The full rank exceeds a quarter of the order.
    have hquarter : f n < 4 * (rowResidues (S n) (f n) (E n)).card := by
      have hx' : (0 : ℝ) < x n := by exact_mod_cast hx0
      have hf' : (0 : ℝ) < f n := by exact_mod_cast hf0
      have h₁ : (x n : ℝ) < 4 * (rowResidues (S n) (x n) (E n)).card := by
        exact_mod_cast hheavyn
      have h₂ : ((rowResidues (S n) (x n) (E n)).card : ℝ) * f n ≤
          (rowResidues (S n) (f n) (E n)).card * x n := by exact_mod_cast hcE'
      have h₃ : (x n : ℝ) * f n < x n * (4 * (rowResidues (S n) (f n) (E n)).card) := by
        linarith [mul_lt_mul_of_pos_right h₁ hf']
      exact_mod_cast lt_of_mul_lt_mul_left h₃ hx'.le
    have htwo : (rowResidues (S n) (f n) (T n)).card ≤ 2 := by omega
    -- The members through `t` use at most two labels modulo `f ≥ 64`.
    have hsub : Anchors.prefixMembers (S n) (T n) ⊆ Finset.Icc (x n) (T n) := by
      intro z hz
      obtain ⟨⟨hz1, hzT⟩, hzS⟩ := Anchors.mem_prefixMembers.mp hz
      exact Finset.mem_Icc.mpr ⟨Nat.sInf_le ⟨hz1, hzS⟩, hzT⟩
    have hlabels : ∀ z ∈ Anchors.prefixMembers (S n) (T n),
        (z : ZMod (f n)) ∈ rowResidues (S n) (f n) (T n) := fun z hz =>
      natCast_mem_rowResidues (Anchors.mem_prefixMembers.mp hz).2
        (Anchors.mem_prefixMembers.mp hz).1.2
    have hcount := card_le_card_labels_mul hsub hlabels (zero_mem_rowResidues _ _ _)
    rw [Anchors.card_prefixMembers] at hcount
    have hdiv : (((T n - x n) / f n : ℕ) : ℝ) ≤ ((T n : ℝ) - x n) / 64 := by
      refine Nat.cast_div_le.trans ?_
      rw [Nat.cast_sub hxTn]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr (by exact_mod_cast hxTn))
        (by norm_num) (by exact_mod_cast h64n)
    have hreal : (semigroupPrefixCard (S n) (T n) : ℝ) ≤
        2 * ((((T n - x n) / f n : ℕ) : ℝ) + 1) := by
      have : semigroupPrefixCard (S n) (T n) ≤ 2 * ((T n - x n) / f n + 1) :=
        hcount.trans (Nat.mul_le_mul_right _ htwo)
      exact_mod_cast this
    have hrhs : (((T n : ℝ) / n - (x n : ℝ) / n) / 32 + 2 / (n : ℝ)) =
        (((T n : ℝ) - x n) / 32 + 2) / n := by ring
    rw [hrhs, div_le_div_iff_of_pos_right hn']
    linarith
  have htop' := htop
  rw [htdef] at htop' hshort
  linarith

end Erdos361.Row0Ranges
