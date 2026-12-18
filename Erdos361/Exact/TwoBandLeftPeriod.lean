module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.QuarterCap
import Erdos361.UpperBound.Rows.T2.HalfPairLabels
import Erdos361.UpperBound.Rows.T3.PairRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The quarter cap for actual periods at 79/280 -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
  {a t : ℝ} {y : ℕ → ℕ}

/-- Once twice the period reaches the cutoff, the doubled tails
exclude every prefix label but two, each of width at most 79/280 - a. -/
private theorem two_band_long_period (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hm : P (79 / 280) = 1 / 20)
    (ha : 9 / 140 < a) (hat : a ≤ t) (hy : IsActualPeriod U S y t)
    (hl : 79 / 280 ≤ 2 * t) (hu : t < 1 / 5)
    (hgt : t / 4 < windowMass P t ((1 + t) / 4)) : False := by
  classical
  obtain ⟨e, _, b, C, θ, μ, -, hself, hnd, -, hb, hC0, hhalf, hmiss, hθ, htails, hμlim,
      hμ0, hPs, -, hpack, -, -, -, -⟩ :=
    T3.pairExcess_rows (d := 420) (Y := t) (u := (1 + t) / 4) (v := (1 + t) / 4)
      (s := 79 / 280) (c₀ := 1 / 2 - t) hP h420 (by norm_num) hy (by linarith) le_rfl
      (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
  have he11 : 11 ≤ e := by
    have hmod := (hself rfl).1
    by_contra! h
    have he : e = 3 ∨ e = 7 := by omega
    apply hnd
    rcases he with he | he <;> rw [he] <;> norm_num
  obtain ⟨μ', lam, hLP⟩ := exists_labelProfile U (show (0 : ℝ) ≤ 79 / 280 by norm_num) e
  have hμeq : μ' = μ := funext fun r => tendsto_nhds_unique (hLP.mass r) (hμlim r)
  rw [hμeq] at hLP
  have htail (c : ZMod e) (hc : c ∈ C) : LabelTail U S e c (1 / 2 - t) :=
    labelTail_of_error hP.le_atTop hθ
      (htails.mono fun n hn z hz hzc => hn z (by rw [hz]; exact hc) hzc.le)
  let L := Finset.univ.filter fun r => 0 < μ r
  let R := (C + C).image fun c => b - c
  have hdisj : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun r hr hr' => ?_
    have hμ := (Finset.mem_filter.mp hr).2
    obtain ⟨c, hc, hcr⟩ := Finset.mem_image.mp hr'
    obtain ⟨x, hx, z, hz, hxz⟩ := Finset.mem_add.mp hc
    have h₂ := T2.labelTail_add_labelTail hP.le_atTop (by linarith) (by linarith)
      (htail x hx) (htail z hz)
    rw [hxz, show c = b - r by rw [← hcr, sub_sub_cancel]] at h₂
    have hrow := labelLeastRow (k := 1) (C := 1 / 2 - t + (1 / 2 - t)) hP hLP hb hμ
      (by linarith) (by simpa using h₂)
    have hp := (labelPacking (NeZero.pos e) hP (by norm_num) hLP hμ).1
    simp only [Nat.cast_one, one_mul] at hrow
    linarith
  have hcard : L.card + R.card ≤ e := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (L ∪ R)
  have hR : R.card = (C + C).card := Finset.card_image_of_injective _ sub_right_injective
  have hdouble := T2.halfSupport_double_card hC0 hhalf hmiss
  have hL : L.card ≤ 2 := by omega
  have hmass : P (79 / 280) * e ≤ L.card * (79 / 280 - a) := by
    have hout (r : ZMod e) (_ : r ∈ Finset.univ) (hr : r ∉ L) : μ r = 0 := by
      refine le_antisymm (not_lt.mp fun h => hr ?_) (hμ0 r)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hPs, ← Finset.sum_subset (Finset.subset_univ L) hout]
    exact (Finset.sum_le_card_nsmul L μ _ fun r _ => hpack r).trans
      (le_of_eq (nsmul_eq_mul _ _))
  have hL' : (L.card : ℝ) ≤ 2 := by exact_mod_cast hL
  have he' : (11 : ℝ) ≤ e := by exact_mod_cast he11
  rw [hm] at hmass
  linarith [mul_le_mul_of_nonneg_right hL' (show (0 : ℝ) ≤ 79 / 280 - a by linarith)]

/-- Every actual period from 9/70 up to 1/5 leaves at least
1/20 - t/4 of the mass below the last window. -/
theorem two_band_period (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P (79 / 280) = 1 / 20) (ha : 9 / 140 < a)
    (hy : IsActualPeriod U S y t) (hl : 9 / 70 ≤ t) (hu : t < 1 / 5) :
    1 / 20 - t / 4 ≤ P (79 / 280 - t) ∧ t ≤ 4 * (79 / 280 - a - 1 / 20) / 3 := by
  have h420 := hS.mono fun _ h => h.1
  have hat : a ≤ t := by
    refine le_of_tendsto_of_tendsto hP.scale hy.tendsto ?_
    filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hyS hyn
    have hy0 : 0 < y n := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    have hx : leastPositive (S n) ≤ y n := Nat.sInf_le ⟨hy0, hyS⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hx) (Nat.cast_nonneg n)
  have hcap : windowMass P t ((1 + t) / 4) ≤ t / 4 := by
    by_contra! hgt
    rcases le_total (79 / 280) (2 * t) with h | h
    · exact two_band_long_period hP h420 hm ha hat hy h hu hgt
    have hbound := (Row1.prefix_le_of_quarter_excess hP h420 hy hat
      (by linarith) (by linarith) (by linarith) hgt).2
    rw [max_eq_right (show (0 : ℝ) ≤ 79 / 280 - 2 * t by linarith)] at hbound
    linarith
  obtain ⟨hmono, -, -⟩ := windowMassBounds (U : Filter ℕ) S P _ t hP.toIsProfile hy
  have htop := (hmono (show 79 / 280 ≤ (1 + t) / 4 by linarith)).trans hcap
  unfold windowMass at htop
  have hlow : 1 / 20 - t / 4 ≤ P (79 / 280 - t) := by linarith
  have hgap : a ≤ 79 / 280 - t := by
    by_contra! h
    have := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h.le
    linarith
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  exact ⟨hlow, by linarith [profile_sub_le hP.toIsProfile hgap]⟩

end Erdos361.Reciprocal
