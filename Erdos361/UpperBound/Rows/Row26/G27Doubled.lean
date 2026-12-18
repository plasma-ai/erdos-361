module

public import Erdos361.UpperBound.Anchors.A15.TripledWidths
public import Erdos361.UpperBound.Rows.Row26.G27Growth

import Erdos361.UpperBound.Anchors.A15.DoubledProfile
import Erdos361.UpperBound.Rows.Row26.GateLarge
import Erdos361.Certificates.Row26Doubled.Ordinary
import Init.Data.List.Scan.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Doubled windows of the right range

A violating doubled pair gives a contracted odd quotient with tails starting at height
`1/2-a`. The ordinary ranks through order 299 are checked at minimum `1/25` and cutoff
`11/36`; the large-order envelope of the left-side gate already suffices at this cutoff.
The remaining individual orders are 9, 13 and 17. -/

@[expose] public section

open Filter Topology

namespace Erdos361.G27

open Shared A15 Row26 Certificates.Row26Doubled
open scoped Pointwise

private def rankUnits : ℕ := 36 * 50 * 23 * 232792560

private def rankWidth (h : ℕ) : ℕ :=
  rankUnits / 36 * 11 - max (rankUnits / 25) ((rankUnits / 50 * 27) / h)

private def rankCapUnits : ℕ := rankUnits / 598 * 33

private def rankOrders : List ℕ :=
  (List.range' 9 292).filter fun e =>
    e % 2 == 1 && 4620 % e != 0 && !([9, 13, 17] : List ℕ).contains e

private def rankScan (e : ℕ) : List ℕ :=
  let ds := divisors e
  let slots := (List.range' 1 ((e - 1) / 2)).map fun j => rankWidth (repetitionsUsing e j ds)
  accumulateWidths (rankWidth 0) slots

private def rankOK (e : ℕ) : Bool :=
  let widths := rankScan e
  let s := (e - 1) / 2
  (List.range (s + 1)).all fun m =>
    let r := min m (s - m)
    decide (widths.getD r 0 + (m - r) * rankWidth 2 ≤ e * rankCapUnits)

private def ranks0 : List ℕ := [19, 23, 25, 27, 29, 31, 37, 39, 41, 43, 45, 47, 49, 51,
  53, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 79, 81, 83,
  85]

private theorem ranks0_ok : ranks0.all rankOK = true := by decide +kernel

private def ranks1 : List ℕ := [87, 89, 91, 93, 95, 97, 99, 101, 103, 107, 109, 111, 113, 115,
  117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143,
  145]

private theorem ranks1_ok : ranks1.all rankOK = true := by decide +kernel

private def ranks2 : List ℕ := [147, 149, 151, 153, 155, 157, 159, 161, 163, 167, 169, 171, 173, 175,
  177, 179, 181, 183, 185, 187, 189, 191, 193, 195, 197, 199, 201, 203,
  205]

private theorem ranks2_ok : ranks2.all rankOK = true := by decide +kernel

private def ranks3 : List ℕ := [207, 209, 211, 213, 215, 217, 219, 221, 223, 225, 227, 229, 233, 235,
  237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 257, 259, 261, 263,
  265]

private theorem ranks3_ok : ranks3.all rankOK = true := by decide +kernel

private def ranks4 : List ℕ := [267, 269, 271, 273, 275, 277, 279, 281, 283, 285, 287, 289, 291, 293,
  295, 297, 299]

private theorem ranks4_ok : ranks4.all rankOK = true := by decide +kernel

private theorem rankList_ok : ∀ e ∈ rankOrders, rankOK e = true := by
  apply List.all_eq_true.mp
  have hs : rankOrders = ranks0 ++ ranks1 ++ ranks2 ++ ranks3 ++ ranks4 := by decide +kernel
  rw [hs]
  simp only [List.all_append, Bool.and_self, ranks0_ok, ranks1_ok, ranks2_ok, ranks3_ok, ranks4_ok]

private theorem rankWidth_cast {h : ℕ} (hh : h ≤ 22) :
    (rankWidth h : ℝ) / rankUnits =
      if h = 0 then (11 / 36 : ℝ) - 1 / 25
      else max 0 ((11 / 36 : ℝ) - max (1 / 25) ((27 / 50) / (h : ℝ))) := by
  interval_cases h <;> norm_num [rankWidth, rankUnits]

private theorem rankAccumulate_eq_scanl (xs : List ℕ) (a : ℕ) :
    accumulateWidths a xs = xs.scanl (· + ·) a := by
  induction xs generalizing a <;> simp [accumulateWidths, List.scanl_cons, *]

private theorem rankScan_getD {e r : ℕ} (hr : r ≤ (e - 1) / 2) :
    (rankScan e).getD r 0 =
      rankWidth 0 + ∑ j ∈ Finset.Icc 1 r, rankWidth (repetitions e j) := by
  let L := (List.range' 1 ((e - 1) / 2)).map fun j => rankWidth (repetitions e j)
  have hi : r < (L.scanl (· + ·) (rankWidth 0)).length := by
    simpa [L] using Nat.lt_succ_of_le hr
  have hscan : rankScan e = L.scanl (· + ·) (rankWidth 0) := by
    simp only [rankScan, rankAccumulate_eq_scanl, L, repetitions]
  rw [hscan, List.getD_eq_getElem _ _ hi, List.getElem_scanl]
  have hsum (xs : List ℕ) (w : ℕ) : xs.foldl (· + ·) w = w + xs.sum := by
    induction xs generalizing w <;> simp [Nat.add_assoc, *]
  unfold L
  rw [← List.map_take, List.take_range'_of_length_ge hr, hsum,
    ← List.sum_toFinset _ (List.nodup_range' (step := 1)), List.toFinset_range'_1_1]

private theorem rank_cap {e : ℕ} (he : e ∈ rankOrders) :
    RankWidthCapAt 4620 (1 / 25) (11 / 36) (33 / 598) e := by
  intro hodd m first hm hmin _ hword
  have he₀ : 0 < e := by obtain ⟨k, hk⟩ := hodd; omega
  let r := min m ((e - 1) / 2 - m)
  have hrm : r ≤ m := min_le_left _ _
  have hr : r ≤ (e - 1) / 2 := hrm.trans hm
  have hsamples (j : ℕ) (hj : j ∈ Finset.Icc 1 r) :
      11 / 36 - first j ≤ (rankWidth (repetitions e j) : ℝ) / rankUnits := by
    have hjb := Finset.mem_Icc.mp hj
    have hj' : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hjb.1, hjb.2.trans hrm⟩
    rw [rankWidth_cast (repetitions_le e j)]
    by_cases hj₀ : repetitions e j = 0
    · rw [ite_eq_left hj₀]
      linarith [hmin j hj']
    · rw [ite_eq_right hj₀]
      have hfloor := hword.repeated hj' (Nat.pos_of_ne_zero hj₀) fun d hd₁ hd hD =>
        repetitions_hit he₀ hd₁ hd hD (Nat.pos_of_ne_zero hj₀)
      have hfloor' : (27 / 50 : ℝ) / repetitions e j ≤ first j := by
        convert hfloor using 1
        norm_num
      have h := max_le (hmin j hj') hfloor'
      exact le_max_of_le_right (sub_le_sub_left h _)
  have hsmall : ∑ j ∈ Finset.Icc 1 r, ((11 / 36 : ℝ) - first j) ≤
      ((∑ j ∈ Finset.Icc 1 r, rankWidth (repetitions e j) : ℕ) : ℝ) / rankUnits := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum hsamples
  have hpair := paired_width_sum_at (c := 11 / 36) (cost := 1 / 2 + 1 / 25) (r := r)
    hodd hm rfl fun _ hj _ hk hjk => hword.paired hodd hj hk hjk
  have hpaired : ∑ j ∈ Finset.Ioc r m, ((11 / 36 : ℝ) - first j) ≤
      (((m - r) * rankWidth 2 : ℕ) : ℝ) / rankUnits := by
    have hwidth₂ : (rankWidth 2 : ℝ) / rankUnits = 11 / 36 - (1 / 2 + 1 / 25) / 2 := by
      rw [rankWidth_cast (by decide : 2 ≤ 22)]
      norm_num
    rw [Nat.cast_mul, mul_div_assoc, hwidth₂]
    exact hpair
  have hsplit : Finset.Icc 1 r ∪ Finset.Ioc r m = Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Ioc r m) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hzero : (rankWidth 0 : ℝ) / rankUnits = 11 / 36 - 1 / 25 := by
    simpa using rankWidth_cast (by decide : 0 ≤ 22)
  rw [← hsplit, Finset.sum_union hdisj]
  refine (add_le_add hzero.ge (add_le_add hsmall hpaired)).trans ?_
  rw [← add_div, ← add_div]
  apply (div_le_iff₀ (by norm_num [rankUnits])).mpr
  have hcheck := rankList_ok e he
  unfold rankOK at hcheck
  have hnum := of_decide_eq_true (List.all_eq_true.mp hcheck m (List.mem_range.mpr (by omega)))
  change (rankScan e).getD r 0 + (m - r) * rankWidth 2 ≤ e * rankCapUnits at hnum
  rw [rankScan_getD hr] at hnum
  have hR : (rankWidth 0 : ℝ) + ((∑ j ∈ Finset.Icc 1 r, rankWidth (repetitions e j) : ℕ) : ℝ) +
      (((m - r) * rankWidth 2 : ℕ) : ℝ) ≤ (e : ℝ) * rankCapUnits := by exact_mod_cast hnum
  have hcap : (rankCapUnits : ℝ) = (33 / 598 : ℝ) * rankUnits := by norm_num [rankCapUnits, rankUnits]
  simpa only [hcap, ← mul_assoc, add_assoc] using hR

/-- The special doubled quotients of the order-thirteen shell. -/
def ThirteenDoubledSpecial : Prop :=
  ∀ (e : ℕ), e ∈ ([9, 13, 17] : List ℕ) →
    ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) → 1 / 25 ≤ a →
      ∀ (L : Finset (ZMod e)) (b : ZMod e), 0 ∈ L → 2 * L.card + 1 = e → b ∉ L + L →
        (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
        (∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) → P (11 / 36) ≤ 33 / 598

/-- The order-thirteen doubled cap reduces to the three special orders. -/
theorem thirteen_doubled (hspecial : ThirteenDoubledSpecial) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha : 1 / 25 ≤ a) (hs₀ : 7 / 23 ≤ s)
    (hs₁ : s ≤ 11 / 36) (hex : Row26.bound s < P s) : WindowPairCapUpTo P a s := by
  intro t u ht _ hu _ hbudget
  by_contra! hviol
  have ha₀ : 0 < a := by linarith
  have h420 : ∀ᶠ n in U, 420 ∣ n :=
    hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  obtain ⟨d, L, b, θ, hd, -, hL₀, hL, hb, hc, hθ, hraw⟩ :=
    exists_contracted_doubled_tails_of_excess hP (leastPositive_actualPeriod hP ha₀) h420 ht hu
      hbudget hviol
  have hb' : ∀ᶠ n : ℕ in U, (n : ZMod d) = b := hraw.mono fun _ hn => hn.2.1
  have hd4620 : ¬ d ∣ 4620 := by
    intro hdv
    obtain ⟨n, hn, hnb⟩ := (hclass.and hb').exists
    apply hb
    refine Finset.mem_add.mpr ⟨0, hL₀, 0, hL₀, ?_⟩
    rw [add_zero, ← hnb, (ZMod.natCast_eq_zero_iff n d).mpr (hdv.trans hn)]
  have htail (r : ZMod d) (hr : r ∈ L) : ProfileTail U S (1 : ZMod d) r (1 / 2 - a) := by
    intro ε hε
    filter_upwards [hraw, hθ.eventually (gt_mem_nhds hε),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hθn hn₀
    intro z hz hzH
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have herr := (div_lt_iff₀ hnR).mp hθn
    have hstart : t + u - 3 * a / 2 ≤ (1 / 2 : ℝ) - a := by linarith only [hbudget]
    have hz' : (z : ZMod d) = r := by simpa only [one_mul] using hz
    exact hn.2.2 z (hz'.symm ▸ hr)
      (by linarith only [hzH, herr, mul_le_mul_of_nonneg_right hstart hnR.le])
  have hcap : P (11 / 36) ≤ 33 / 598 := by
    by_cases hd₁ : 301 ≤ d
    · have hlarge : TailCap (11 / 36) (33 / 598) d :=
        tailCap_of_mixedRankWidthCap (by norm_num) (by norm_num) (by norm_num)
          (large_mixedRankWidthCap (by norm_num) (by norm_num) (by norm_num) hd₁)
      exact hlarge U S P a hP hclass (by linarith) L b hL₀ hL hb hc hb' htail
    by_cases hspec : d ∈ ([9, 13, 17] : List ℕ)
    · exact hspecial d hspec U S P a hP hclass ha L b hL₀ hL hb hb' htail
    have hodd : Odd d := ⟨L.card, by omega⟩
    have hmod : 4620 % d ≠ 0 := fun h => hd4620 (Nat.dvd_of_mod_eq_zero h)
    have hord : d ∈ rankOrders := List.mem_filter.mpr
      ⟨List.mem_range'_1.mpr ⟨hd, by omega⟩, by simp [Nat.odd_iff.mp hodd, hmod, hspec]⟩
    exact profile_le_of_rankWidths hP hclass ha (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (rank_cap hord) L b hL₀ hL hc hb' htail
  have hmono := profile_monotone hP.toIsProfile hs₁
  unfold Row26.bound at hex
  linarith

/-- The entire order-thirteen band follows from the three exceptional doubled orders. -/
theorem thirteen_of_special (hspecial : ThirteenDoubledSpecial) {s : ℝ}
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) :
    ScaledPrefixBound 4620 s (Row26.bound s) ((4 * s - 1) / 5)
      (min (631 / 10000) (8 * Row26.bound s / 7)) :=
  thirteen hs₀ hs₁ fun _ _ _ _ hP hD ha _ hex =>
    thirteen_doubled hspecial hP hD (by linarith) hs₀ hs₁ hex

end Erdos361.G27
