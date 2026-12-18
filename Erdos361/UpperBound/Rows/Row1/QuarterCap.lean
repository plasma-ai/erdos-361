module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.P8Packing
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Erdos361.UpperBound.Rows.T3.PairRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 1: the quarter cap of a period

Put `s = 79/280`, and take an actual period of
scale `Y ∈ (9/140, 1/2]` with `Y ≥ a` on multiples of 420. If the last window through
`(1 + Y)/4` carries more than `Y/4`, the two equal slots saturate (`T3.pairExcess_rows`): an
order `e ≡ 3 mod 4` with `e ∤ 420`, so `e = 11` or `e ≥ 19`, and a half-word `C` with tails
from `1/2 - Y`, whose doubled support `2C` has at least `e - 2` labels and tails from `1 - 2Y`.

- As `1/2 - Y + 2 s < 1`, the word `C + 2L` misses the target for the labels `L` of the prefix
  and zero, so `17 |L| ≤ 5 e` (`A10.halfSupport_twoSlotPacking`), and each label carries at
  most `s - a`.
- A prefix label in `b - 2C` starts at `2Y` or later, so it carries at most `(s - 2Y)₊`. At most
  two labels lie outside `b - 2C`.

Hence `17 P(s) ≤ 5 (s - a)` and `P(s) ≤ (5/17)(s - 2Y)₊ + 2 (2Y - a)/11`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row1

open Shared

/-- **The quarter cap of a period.** On multiples of 420, an actual period of scale
`Y ∈ (9/140, 1/2]` with `a ≤ Y` whose last window through `(1 + Y)/4` carries more than `Y/4`
bounds the prefix through `79/280` by `(5/17)(79/280 - a)` and by
`(5/17)(79/280 - 2Y)₊ + 2 (2Y - a)/11`. -/
theorem prefix_le_of_quarter_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hy : IsActualPeriod U S y Y) (haY : a ≤ Y) (hY : 9 / 140 < Y) (hY' : Y ≤ 1 / 2)
    (has : a ≤ 79 / 280) (hgt : Y / 4 < windowMass P Y ((1 + Y) / 4)) :
    17 * P (79 / 280) ≤ 5 * (79 / 280 - a) ∧
      P (79 / 280) ≤ 5 / 17 * max 0 (79 / 280 - 2 * Y) + 2 * (2 * Y - a) / 11 := by
  classical
  have ha0 : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  obtain ⟨e, _, b, C, θ, μ, hodd, hself, hnd, -, hb, hC0, hhalf, hmiss, hθ, htails, hμlim, hμ0,
      hPs, -, hpack, hrows, -, -, -⟩ :=
    T3.pairExcess_rows (d := 420) (Y := Y) (u := (1 + Y) / 4) (v := (1 + Y) / 4) (s := 79 / 280)
      (c₀ := 1 / 2 - Y) hP h420 (by norm_num) hy (by linarith) le_rfl (by linarith)
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith) has (by linarith)
  obtain ⟨hmod, -⟩ := hself rfl
  -- The labels of the prefix, with zero, miss the target in `C + 2L`.
  obtain ⟨L, hL⟩ : ∃ L : Finset (ZMod e), L = insert 0 (Finset.univ.filter fun r => 0 < μ r) :=
    ⟨_, rfl⟩
  have hL0 : (0 : ZMod e) ∈ L := by
    rw [hL]
    exact Finset.mem_insert_self _ _
  have hLmem (r : ZMod e) (hr : r ∈ L) : r = 0 ∨ (r ≠ 0 ∧ 0 < μ r) := by
    rw [hL, Finset.mem_insert, Finset.mem_filter] at hr
    by_cases h0 : r = 0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, (hr.resolve_left h0).2⟩
  have hLout (r : ZMod e) (hr : r ∉ L) : μ r = 0 := by
    refine le_antisymm (not_lt.mp fun h => hr ?_) (hμ0 r)
    rw [hL]
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hrow₁ (r : ZMod e) (hr : r ≠ 0 ∧ 0 < μ r) (hc : b - r ∈ C) : False := by
    have h := hrows 1 ![r] le_rfl (fun i => by fin_cases i; simp [hr]) (by simpa using hc)
    norm_num at h
    linarith [hr.2]
  have hrow₂ (r q : ZMod e) (hr : r ≠ 0 ∧ 0 < μ r) (hq : q ≠ 0 ∧ 0 < μ q)
      (hc : b - (r + q) ∈ C) : False := by
    have h := hrows 2 ![r, q] (by norm_num) (fun i => by fin_cases i <;> simp [hr, hq])
      (by simpa [Fin.sum_univ_two] using hc)
    norm_num [Fin.sum_univ_two] at h
    linarith [hr.2, hq.2]
  have hLmiss : b ∉ C + L + L := by
    intro h
    obtain ⟨w, hw, q, hq, hwq⟩ := Finset.mem_add.mp h
    obtain ⟨c, hc, r, hr, rfl⟩ := Finset.mem_add.mp hw
    have hcb : c = b - (r + q) := by
      rw [← hwq]
      ring
    rcases hLmem r hr with rfl | hr' <;> rcases hLmem q hq with rfl | hq'
    · exact hmiss (by simpa [hcb] using Finset.add_mem_add hc hC0)
    · exact hrow₁ q hq' (by simpa [hcb] using hc)
    · exact hrow₁ r hr' (by simpa [hcb] using hc)
    · exact hrow₂ r q hr' hq' (by rw [← hcb]; exact hc)
  obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
  have hpacking := A10.halfSupport_twoSlotPacking hodd
    ((show 60 ∣ 420 by norm_num).trans hn) hC0 hL0 hhalf (hbn ▸ hLmiss)
  -- The order is `11` or at least `19`, so `17 |L| ≤ 5 e`.
  have horder (k : ℕ) (h₁ : k % 4 = 3) (h₂ : ¬ k ∣ 420) : k = 11 ∨ 19 ≤ k := by
    by_contra! h
    obtain ⟨h11, hk⟩ := h
    interval_cases k <;> omega
  have hrank : 17 * L.card ≤ 5 * e := by
    rcases horder e hmod hnd with h | h <;> omega
  have he11 : 11 ≤ e := by
    rcases horder e hmod hnd with h | h <;> omega
  -- A positive-mass label in `b - 2C` starts at `2Y` or later.
  obtain ⟨μ', lam, hLP⟩ := exists_labelProfile U (show (0 : ℝ) ≤ 79 / 280 by norm_num) e
  have hμeq : μ' = μ := funext fun r => tendsto_nhds_unique (hLP.mass r) (hμlim r)
  rw [hμeq] at hLP
  have htail (c : ZMod e) (hc : c ∈ C) : LabelTail U S e c (1 / 2 - Y) :=
    labelTail_of_error (C := 1 / 2 - Y) hP.le_atTop hθ
      (htails.mono fun n hn z hz hzc => hn z (by rw [hz]; exact hc) hzc.le)
  have hrow2C (r : ZMod e) (hr : 0 < μ r) (hc : b - r ∈ C + C) :
      μ r ≤ 79 / 280 - 2 * Y := by
    obtain ⟨c₁, hc₁, c₂, hc₂, hcc⟩ := Finset.mem_add.mp hc
    have h₂ := T2.labelTail_add_labelTail hP.le_atTop (by linarith) (by linarith)
      (htail c₁ hc₁) (htail c₂ hc₂)
    rw [hcc] at h₂
    have hrow := labelLeastRow (k := 1) (C := 1 / 2 - Y + (1 / 2 - Y)) hP hLP hb hr
      (by linarith) (by simpa using h₂)
    have hp := (labelPacking (NeZero.pos e) hP (by norm_num) hLP hr).1
    simp only [Nat.cast_one, one_mul] at hrow
    linarith
  -- At most two labels lie outside `b - 2C`.
  set Ref := (C + C).image fun c => b - c with hRef
  have hRefcard : Ref.card = (C + C).card := Finset.card_image_of_injective _ sub_right_injective
  set Out := Finset.univ.filter fun r : ZMod e => r ∉ Ref with hOut
  have hdisj : Disjoint Out Ref := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    exact (Finset.mem_filter.mp hr).2 hr'
  have hcard : Out.card + Ref.card ≤ e := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (Out ∪ Ref)
  have hdouble := T2.halfSupport_double_card hC0 hhalf hmiss
  have hLout2 : (L.filter fun r => r ∉ Ref).card ≤ 2 := by
    have := Finset.card_le_card (s := L.filter fun r => r ∉ Ref) (t := Out) fun r hr =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    omega
  -- Each label of `L` carries at most `(s - 2Y)₊`, plus `2Y - a` outside `b - 2C`.
  have hbound (r : ZMod e) (_ : r ∈ L) :
      μ r ≤ max 0 (79 / 280 - 2 * Y) + if r ∈ Ref then 0 else 2 * Y - a := by
    split_ifs with hrR
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hrR
      rcases (hμ0 (b - c)).lt_or_eq with h | h
      · linarith [hrow2C (b - c) h (by simpa using hc), le_max_right 0 (79 / 280 - 2 * Y)]
      · linarith [le_max_left 0 (79 / 280 - 2 * Y)]
    · linarith [hpack r, le_max_right 0 (79 / 280 - 2 * Y)]
  -- The prefix mass lies in the labels of `L`.
  have hsumL : P (79 / 280) * e = ∑ r ∈ L, μ r := by
    rw [hPs, ← Finset.sum_subset (Finset.subset_univ L) fun r _ hr => hLout r hr]
  have hmass : P (79 / 280) * e ≤ L.card * (79 / 280 - a) := by
    rw [hsumL]
    exact (Finset.sum_le_card_nsmul L μ _ fun r _ => hpack r).trans
      (le_of_eq (nsmul_eq_mul _ _))
  have hsplit : P (79 / 280) * e ≤ L.card * max 0 (79 / 280 - 2 * Y) +
      (L.filter fun r => r ∉ Ref).card * (2 * Y - a) := by
    rw [hsumL]
    refine (Finset.sum_le_sum hbound).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
      Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hrank' : (17 : ℝ) * L.card ≤ 5 * e := by exact_mod_cast hrank
  have he11' : (11 : ℝ) ≤ e := by exact_mod_cast he11
  have hout' : ((L.filter fun r => r ∉ Ref).card : ℝ) ≤ 2 := by exact_mod_cast hLout2
  have he0 : (0 : ℝ) < e := by linarith
  have hM := le_max_left 0 (79 / 280 - 2 * Y)
  constructor
  · by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right hrank' (show (0 : ℝ) ≤ 79 / 280 - a by linarith),
      mul_lt_mul_of_pos_right h he0]
  · by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right hrank' hM, mul_lt_mul_of_pos_right h he0,
      mul_le_mul_of_nonneg_right he11' (show (0 : ℝ) ≤ 2 * Y - a by linarith),
      mul_le_mul_of_nonneg_right hout' (show (0 : ℝ) ≤ 2 * Y - a by linarith)]

end Erdos361.Row1
