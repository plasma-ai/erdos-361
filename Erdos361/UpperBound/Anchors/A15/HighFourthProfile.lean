module

public import Erdos361.UpperBound.Anchors.A15.HighGrowthGeometry
public import Erdos361.Certificates.A15Powers.HighFourth
public import Erdos361.UpperBound.Rows.Row20.Basic

import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.PureWidths
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical widths in the exceptional fourth-strip quotient -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A15

open Shared Row20 T6 Certificates Certificates.A15Powers

private theorem thirteen_unit : ∀ q : ZMod 13, q ≠ 0 →
    ∃ u : Fin 13, u.val.Coprime 13 ∧ (u.val : ZMod 13) * q = 1 := by decide +kernel

private theorem lowTarget_mem : ∀ q : Fin 13, q.val ≤ 7 → q.val ∈ power 13 [0, 1] 7 := by
  decide +kernel

/-- At the fourth strip's actual lower scale the exceptional order thirteen
needs only packing and symmetric width comparisons. -/
theorem high_fourth_thirteen_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {x T : ℕ → ℕ} (hP : StandingProfile U S P a)
    (ha : 921 / 15400 ≤ a) (hx : IsActualPeriod U S x a)
    {Q : Finset (ZMod 13)} (hcard : Q.card = 2) (hzero : 0 ∈ Q) {b : ZMod 13}
    (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (hfix : ∀ᶠ n : ℕ in U, (n : ZMod 13) = b ∧ GrowthQuotient (S n) n (x n) 13 (T n) ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod 13) = Q)
    (hT : ∀ n, (T n : ℝ) ≤ (921 / 7700) * n) : P anchor ≤ 371 / 7150 := by
  obtain ⟨q, hq, hQ⟩ : ∃ q : ZMod 13, q ≠ 0 ∧ Q = {0, q} := by
    obtain ⟨q, r, hqr, hQr⟩ := Finset.card_eq_two.mp hcard
    rw [hQr] at hzero
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzero
    rcases hzero with h | h
    · subst q
      exact ⟨r, hqr.symm, hQr⟩
    · subst r
      exact ⟨q, hqr, hQr.trans (Finset.pair_comm _ _)⟩
  obtain ⟨u, hu, huq⟩ := thirteen_unit q hq
  let v : ZMod 13 := u.val
  have hv : IsUnit v := (ZMod.isUnit_iff_coprime u.val 13).mpr hu
  let B : ℕ := (v * b).val
  have hBl : B < 13 := ZMod.val_lt _
  have hlift (i : ℕ) (hi : i ∈ [0, 1]) : ∃ p ∈ Q, v * p = (i : ZMod 13) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨0, hzero, by simp⟩
    · exact ⟨q, by simp [hQ], by simpa only [Nat.cast_one] using huq⟩
  have hB : 8 ≤ B := by
    by_contra! h
    have hB7 : B ≤ 7 := by omega
    obtain ⟨r, hr, hr'⟩ := power_list_lifts hlift 7 B (lowTarget_mem ⟨B, hBl⟩ hB7)
    have heq : r = b := hv.mul_left_cancel (hr'.trans (ZMod.natCast_zmod_val _))
    exact hmiss (heq ▸ hr)
  let g := highFourthGate B
  have hrows (h : ℕ) (hh : 2 ≤ h) (_ : h ≤ g.tailLimit) (i : ℕ)
      (hi : i ∈ power g.order [0, 1] h) : ProfileTail U S v (i : ZMod g.order) (height g h).val := by
    obtain ⟨r, hr, hr'⟩ := power_list_lifts hlift h i hi
    intro ε hε
    filter_upwards [hfix, hx.mem] with n hn hxS z hz hz'
    have hg : ((height g h).val : ℝ) = (h : ℝ) * (921 / 7700) := by
      change ((height (highFourthGate B) h).val : ℝ) = _
      rw [highFourth_height]
      push_cast
      norm_num
    have hres : (z : ZMod 13) = r := hv.mul_left_cancel (hz.trans hr'.symm)
    have hcut : h * T n ≤ z := by
      have hmul := mul_le_mul_of_nonneg_left (hT n) (Nat.cast_nonneg (α := ℝ) h)
      rw [hg] at hz'
      have hεn := mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)
      have hl : (h : ℝ) * T n ≤ z := by linarith only [hmul, hz', hεn]
      exact_mod_cast hl
    have hres' : (z : ZMod 13) ∈ sumFinset (fun _ : Fin h =>
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod 13)) := by
      rw [hn.2.2, hres]
      exact hr
    exact growth_tail hxS hn.2.1.2.1 hn.2.1.2.2.2.1 hh hcut hres'
  have hc : (g.cutoff.val : ℝ) = anchor := by norm_num [g, highFourthGate, NQ.val_ofFrac, anchor]
  have hC : (0 : ℝ) ≤ g.cutoff.val := by rw [hc]; norm_num [anchor]
  have hv' : IsUnit (u.val : ZMod g.order) := hv
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hC (by change 0 < 13; decide : 0 < g.order) hv'
  have htarget : ∀ᶠ n : ℕ in U, (u.val : ZMod g.order) * (n : ZMod g.order) = g.target := by
    filter_upwards [hfix] with n hn
    change v * (n : ZMod 13) = (B : ZMod 13)
    rw [hn.1]
    exact (ZMod.natCast_zmod_val _).symm
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows g [0, 1] w := pure_widthRows_of_tails D hP hv'
    (by simpa [g, highFourthGate, NQ.val_ofFrac] using ha)
    (by norm_num [g, highFourthGate, NQ.val_ofFrac]) (by change 0 < B; omega) hBl htarget hrows
  have hsub : insert 0 E ⊆ Finset.range 13 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr (by decide)
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ((List.range 13).map w).sum = (13 : ℝ) * P g.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  have hbnd := highFourth_score hB hBl hw
  rw [hsum, hc] at hbnd
  norm_num [highFourthGate, NQ.val_ofFrac] at hbnd
  linarith only [hbnd]

end Erdos361.A15
