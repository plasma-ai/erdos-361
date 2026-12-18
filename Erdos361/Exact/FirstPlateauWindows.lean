module

import all Erdos361.UpperBound.Rows.Row1.MiddleWindows
public import Erdos361.Exact.FirstPlateauQuarter
import Erdos361.Exact.FirstPlateauMargins
import Erdos361.Exact.FirstPlateauTriple
import Erdos361.Exact.FirstPlateauBandsSound
import Erdos361.Exact.FirstPlateauHalf
import Erdos361.Exact.FirstPlateauFourth
import Erdos361.Exact.FirstPlateauPure

public import Erdos361.UpperBound.Rows.Row1.MiddleReplay
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.Row1.SmallSaturatedPair
import Erdos361.UpperBound.Rows.Row1.SaturatedBandSound
import Erdos361.UpperBound.Rows.Row1.StrongerFourth
import Erdos361.UpperBound.Rows.Row1.SharpPower
import Erdos361.UpperBound.Rows.Row1.PureRank
import Erdos361.UpperBound.Rows.Row19.Prefix
import Erdos361.UpperBound.Rows.Row19.Block
import Erdos361.UpperBound.Rows.Row19.HighRate
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The selected physical inequalities at equality -/

@[expose] public section

open Filter

namespace Erdos361.Row1.FirstPlateau

open Shared Erdos361.Certificates Certificates.MovingCells Certificates.Row1Middle

/-- The physical inequalities of the selected ledger, with the source kind retained
on each row. The numerical cover and weighted costs are checked separately. -/
def Rows : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 1 / 20 ≤ P (79 / 280) →
    ∀ c ∈ cells, (c.lo.val : ℝ) ≤ a → a ≤ c.hi.val → ∀ r ∈ c.rows,
      (∑ i ∈ Finset.range c.bins, coeff r.row i * windowMass P a (79 / 280 - i * a)) ≤
        (r.row.cost00.val : ℝ)

private theorem physical_saturated_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hex : 1 / 20 ≤ P (79 / 280)) {c : ScaleCell} {r : SelectedRow}
    (hcheck : cellOK c.cell = true) (haPos : 0 < a) (ha₀ : (c.lo.val : ℝ) ≤ a) (ha₁ : a ≤ c.hi.val)
    {k i j : ℕ} {B : SatBands} (hpair : pairOK c r 2 k i j (1 / 2) = true)
    (hB : satBandsOK c.lo (saturatedBudget c k i j) B = true) (hstrict : strictBands c.lo B = true) :
    (∑ q ∈ Finset.range c.bins, coeff r.row q * windowMass P a (79 / 280 - q * a)) ≤
      (r.row.cost00.val : ℝ) := by
  obtain ⟨hell, ⟨bands⟩⟩ := strict_bands hB hstrict
  refine physical_pair_of_witness hP hcheck haPos ha₀ ha₁ (by decide) hpair ?_
  intro y Y u v hy hu huv hv hbud hYlo htot
  norm_num at hbud
  have hheight : u + v - 3 * Y / 2 ≤ 1 - ((saturatedBudget c k i j).val : ℝ) := by
    rw [saturatedBudget_val]
    have ht := htot.trans (le_max_left _ 0)
    have ht' : u + v - 3 * Y / 2 + (3 / 2) * (k * (c.lo.val : ℝ)) ≤
        min (max (2 * (79 / 280 : ℝ) - (i + j : ℕ) * (c.lo.val : ℝ)) 0)
          ((1 + k * (c.lo.val : ℝ)) / 2) := le_min (by linarith) (by linarith)
    linarith
  have h := windowMass_pair_le_half_of_bands hP h420 hex hy hu huv hbud ha₀ hell hheight bands
  have hhalf : (((1 / 2 : NQ).val : ℚ) : ℝ) = 1 / 2 := by
    change ((NQ.ofFrac 1 2).val : ℝ) = _
    norm_num [frac_val 1 (by decide : 0 < 2)]
  rw [hhalf, mul_one_div]
  exact h

/-- The checked windows supply the physical rows of the middle replay. -/
theorem selected_rows (hquarter : QuarterCap) : Rows := by
  intro U S P a hP h420 hex c hc ha₀ ha₁ r hr
  have hcutoff : ((NQ.ofFrac 79 280).val : ℝ) = 79 / 280 := middleCutoff_val
  have hbench : ((NQ.ofFrac 1 20).val : ℝ) = 1 / 20 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using frac_val 1 (by decide : 0 < 20)
  have hhigh (k i : ℕ) : ((strictTuple c k i).bench.val : ℝ) < P (strictTuple c k i).cutoff.val := by
    change ((NQ.ofFrac 4999999999 100000000000).val : ℝ) < P ((NQ.ofFrac 79 280).val : ℝ)
    rw [hcutoff, frac_val _ (by decide : 0 < 100000000000)]
    exact lt_of_lt_of_le (by norm_num) hex
  have hstrict := List.all_eq_true.mp (List.all_eq_true.mp rows_checked c hc) r hr
  have hcLo := cast_le (List.all_eq_true.mp cellLowers_checked c hc)
  have hcLo' : shortEnd ≤ (c.lo.val : ℝ) := by
    change ((NQ.ofFrac 227911 10329634).val : ℝ) ≤ c.lo.val at hcLo
    rw [frac_val 227911 (by decide : 0 < 10329634)] at hcLo
    simpa only [shortEnd, Nat.cast_ofNat] using hcLo
  have ha' := hcLo'.trans ha₀
  have haPos : 0 < a := (by norm_num [shortEnd] : (0 : ℝ) < shortEnd).trans_le ha'
  have haEarly : earlyEnd ≤ a := (by norm_num [earlyEnd, shortEnd] : earlyEnd ≤ shortEnd).trans ha'
  have hok := (List.all_eq_true.mp (List.all_eq_true.mp rowWitnesses_checked c hc)) r hr
  have hcheck : cellOK c.cell = true := by
    have h := slab_checked
    simp only [slabOK, Bool.and_eq_true, slab] at h
    exact List.all_eq_true.mp h.1 c.cell (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hf (i : ℕ) (hi : c.bins ≤ i) : windowMass P a (79 / 280 - i * a) = 0 :=
    window_eq_zero hP hcheck ha₀ hi
  have hmon := (windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP haPos)).1
  have hrateSix : ((NQ.ofFrac 6 11).val : ℝ) = 6 / 11 := by
    simpa only [Nat.cast_ofNat] using frac_val 6 (by decide : 0 < 11)
  have hrateTwo : ((NQ.ofFrac 2 7).val : ℝ) = 2 / 7 := by
    simpa only [Nat.cast_ofNat] using frac_val 2 (by decide : 0 < 7)
  cases hk : r.kind with
  | physicalPure h =>
    simp only [rowWitnessOK, hk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hshape, hh, hlo, hhi⟩ := hok
    have hd : 0 < pureDen h := by rcases hh with rfl | rfl <;> decide
    have hloR : (pureLower h : ℝ) ≤ c.lo.val := by exact_mod_cast hlo
    have hhiR : (c.hi.val : ℝ) ≤ 59 / 1000 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hhi
    refine physical_pure_block hP hcheck haPos ha₀ ha₁ hd hshape ?_
    intro y Y t hy hY _ ht hbud hT _ _
    norm_num at hY
    subst Y
    have hT' : t ≤ 79 / 280 - 3 * (pureLower h : ℝ) := by
      norm_num at hT
      linarith only [hT, hloR]
    exact windowMass_le_pureRank hh hP h420 hy (hloR.trans ha₀) (ha₁.trans hhiR) ht hT' hbud hex
  | sharpPower5 k i =>
    rw [rowWitnessOK, hk] at hok
    obtain ⟨hshape, _⟩ := Bool.and_eq_true_iff.mp hok
    refine physical_pure_block hP hcheck haPos ha₀ ha₁ (by decide) hshape ?_
    rw [strictRow, hk] at hstrict
    intro _ Y t _ hYeq hk ht hbud _ hT hY
    subst Y
    refine le_trans (windowMass_le_sharpPower (tp := strictTuple c k i) hP h420 haPos T4Generator.highCases5_ok (by decide)
      hstrict hk ht hbud hT hY (hhigh k i)) (by rw [mul_comm])
  | highPower5 k i =>
    rw [rowWitnessOK, hk] at hok
    obtain ⟨hshape, _⟩ := Bool.and_eq_true_iff.mp hok
    refine physical_pure_block hP hcheck haPos ha₀ ha₁ (by decide) hshape ?_
    rw [strictRow, hk] at hstrict
    intro _ Y t _ hYeq hk ht hbud _ hT hY
    subst Y
    refine le_trans (Row19.windowMass_le_highRate (tp := strictTuple c k i) hP h420 haPos T4Generator.highCases5_ok (by decide)
      hstrict hk ht hbud hT hY (hhigh k i)) (by rw [mul_comm])
  | highPower6 k i =>
    rw [rowWitnessOK, hk] at hok
    obtain ⟨hshape, _⟩ := Bool.and_eq_true_iff.mp hok
    refine physical_pure_block hP hcheck haPos ha₀ ha₁ (by decide) hshape ?_
    rw [strictRow, hk] at hstrict
    intro _ Y t _ hYeq hk ht hbud _ hT hY
    subst Y
    refine le_trans (Row19.windowMass_le_highRate (tp := strictTuple c k i) hP h420 haPos T4Generator.highCases6_ok (by decide)
      hstrict hk ht hbud hT hY (hhigh k i)) (by rw [mul_comm])
  | strongerFourth p q k i =>
    simp only [rowWitnessOK, hk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hshape, hq, hrate⟩, _⟩ := hok
    refine physical_pure_block hP hcheck haPos ha₀ ha₁ hq hshape ?_
    intro y Y t hy _ _ ht hbud hT _ hY
    have hrate' : (13 / 51 : ℝ) ≤ (p : ℝ) / q := by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr hrate
    exact windowMass_le_strongerFourth hP h420 hy hq hrate' ht
      (by norm_num at hbud; exact hbud) (NQ.val_nonneg _) ha₀ hT
      (by simpa only [highTuple, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast] using hY)
      (by simpa only [strictRow, hk] using hstrict) hex
  | movingHalf k i j =>
    rw [rowWitnessOK, hk] at hok
    refine physical_pair_of_witness hP hcheck haPos ha₀ ha₁ (by decide) hok ?_
    intro y Y u v hy hu huv hv hbud _ _
    change _ ≤ Y * ((NQ.ofFrac 6 11).val : ℝ)
    rw [hrateSix]
    exact windowMass_pair_le_sixEleven hP h420 hy hu huv hv
      (by norm_num at hbud; exact hbud)
  | quarter k i j =>
    rw [rowWitnessOK, hk] at hok
    refine physical_pair_of_witness hP hcheck haPos ha₀ ha₁ (by decide) hok ?_
    intro y Y u v hy hu huv hv hbud _ _
    change _ ≤ Y * ((NQ.ofFrac 2 7).val : ℝ)
    rw [hrateTwo]
    exact hquarter hP h420 hex hy hu huv hv
      (by norm_num at hbud; exact hbud)
  | ordinaryFourth k i =>
    rw [rowWitnessOK, hk] at hok
    have h := physical_pair_of_witness hP hcheck haPos ha₀ ha₁ (by decide) hok (by
      intro y Y u v hy hu huv hv hbud _ _
      change _ ≤ Y * ((NQ.ofFrac 6 11).val : ℝ)
      rw [hrateSix]
      exact windowMass_pair_le_sixEleven hP h420 hy hu huv hv
        (by norm_num at hbud; exact hbud))
    rw [weighted_row_eq hf] at h ⊢
    simp only [SelectedRow.doubled, List.map_append, List.sum_append, SelectedRow.row,
      SQ.val_ofNQ, NQ.val_nsmul, Rat.cast_mul, Nat.cast_ofNat] at h
    simp only [SelectedRow.row, SQ.val_ofNQ]
    linarith only [h]
  | «prefix» i =>
    rw [rowWitnessOK, hk] at hok
    have hlo : 0 < (c.lo.val : ℝ) := (by norm_num [shortEnd] : (0 : ℝ) < shortEnd).trans_le hcLo'
    have hpre := Row19.prefixRow_holds hP h420 hlo ha₀ ha₁ hok
    change (∑ q ∈ Finset.range c.bins, (prefixBase c r i).row.coeff q *
      Row19.generatorWindows P a ((NQ.ofFrac 79 280).val : ℝ) q) ≤ (r.cost.val : ℝ) at hpre
    rw [hcutoff] at hpre
    have hcoeff (q : ℕ) (hq : q ∈ Finset.range c.bins) :
        (prefixBase c r i).row.coeff q = coeff r.row q := by
      have hq' := Finset.mem_range.mp hq
      simp [prefixBase, T4Generator.Row.coeff, coeff, SelectedRow.row, List.getD_eq_getElem?_getD, hq']
    have hsum :
        (∑ q ∈ Finset.range c.bins, (prefixBase c r i).row.coeff q * windowMass P a (79 / 280 - q * a)) =
        ∑ q ∈ Finset.range c.bins, coeff r.row q * windowMass P a (79 / 280 - q * a) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hcoeff q hq]
    rw [← hsum]
    simpa only [Row19.generatorWindows, SelectedRow.row, SQ.val_ofNQ] using hpre
  | slot i =>
    simp only [rowWitnessOK, hk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hok
    obtain ⟨⟨hi, hp, hn⟩, hcost⟩ := hok
    rw [weighted_row_eq hf, hp, hn]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sub_zero]
    rcases hcost with hrank | hwidth
    · have htop := triple_cap hP h420 hex (leastPositive_actualPeriod hP haPos) haEarly le_rfl
      have hi' : (79 / 280 : ℝ) - (i : ℝ) * a ≤ 79 / 280 := sub_le_self _ (by positivity)
      have hwindow := (hmon hi').trans htop
      have hcast := cast_le hrank
      simp only [NQ.val_mul, Rat.cast_mul] at hcast
      have hrate : ((NQ.ofFrac 10 29).val : ℝ) = 10 / 29 := by
        simpa only [Nat.cast_ofNat] using frac_val 10 (by decide : 0 < 29)
      change ((NQ.ofFrac 10 29).val : ℝ) * c.hi.val ≤ r.cost.val at hcast
      rw [hrate] at hcast
      simp only [SelectedRow.row, SQ.val_ofNQ]
      exact hwindow.trans ((mul_le_mul_of_nonneg_left ha₁ (by norm_num : (0 : ℝ) ≤ 10 / 29)).trans hcast)
    · have hwindow : windowMass P a (79 / 280 - i * a) ≤ max 0 (79 / 280 - (i + 1) * a) := by
        have hp := profile_le_width hP (79 / 280 - i * a)
        have hz := profile_nonneg hP.toIsProfile (79 / 280 - i * a - a)
        unfold windowMass
        have ht : (79 / 280 : ℝ) - i * a - a = 79 / 280 - (i + 1) * a := by ring
        rw [ht] at hp
        exact (sub_le_self _ hz).trans hp
      have hcast := cast_le hwidth
      simp only [NQ.val_tsub, NQ.val_nsmul, Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_zero,
        Nat.cast_add, Nat.cast_one] at hcast
      push_cast at hcast
      change max (((NQ.ofFrac 79 280).val : ℝ) - (i + 1 : ℝ) * c.lo.val) 0 ≤ r.cost.val at hcast
      rw [hcutoff, max_comm] at hcast
      have hm : (i + 1 : ℝ) * c.lo.val ≤ (i + 1) * a :=
        mul_le_mul_of_nonneg_left ha₀ (by positivity)
      exact hwindow.trans ((max_le_max_left _ (sub_le_sub_left hm _)).trans
        (by simpa only [SelectedRow.row, SQ.val_ofNQ] using hcast))
  | saturatedDouble k i j B =>
    simp only [rowWitnessOK, hk, Bool.and_eq_true] at hok
    exact physical_saturated_pair hP h420 hex hcheck haPos ha₀ ha₁ hok.1 hok.2
      (by simpa only [strictRow, hk] using hstrict)
  | saturatedFourth k i B =>
    simp only [rowWitnessOK, hk, Bool.and_eq_true] at hok
    have h := physical_saturated_pair hP h420 hex hcheck haPos ha₀ ha₁ hok.1 hok.2
      (by simpa only [strictRow, hk] using hstrict)
    rw [weighted_row_eq hf] at h ⊢
    simp only [SelectedRow.doubled, List.map_append, List.sum_append, SelectedRow.row,
      SQ.val_ofNQ, NQ.val_nsmul, Rat.cast_mul, Nat.cast_ofNat] at h
    simp only [SelectedRow.row, SQ.val_ofNQ]
    linarith only [h]
  | strongerHalf =>
    simp only [rowWitnessOK, hk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hp, hn⟩, hlo⟩, hhi⟩, hcost⟩ := hok
    have hlow : (363 / 10000 : ℝ) ≤ c.lo.val := by
      have h := cast_le hlo
      change ((NQ.ofFrac 363 10000).val : ℝ) ≤ c.lo.val at h
      rw [frac_val 363 (by decide : 0 < 10000)] at h
      simpa only [Nat.cast_ofNat] using h
    have hhigh : (c.hi.val : ℝ) ≤ 1 / 20 := by
      have h := cast_le hhi
      change (c.hi.val : ℝ) ≤ (NQ.ofFrac 1 20).val at h
      rwa [hbench] at h
    have h := windowMass_stronger_half hP h420 hex (hlow.trans ha₀) (ha₁.trans hhigh)
    have hbound := cast_le hcost
    have hrate : ((NQ.ofFrac 7 13).val : ℝ) = 7 / 13 := by
      simpa only [Nat.cast_ofNat] using frac_val 7 (by decide : 0 < 13)
    simp only [NQ.val_mul, Rat.cast_mul] at hbound
    change ((NQ.ofFrac 7 13).val : ℝ) * c.hi.val ≤ r.cost.val at hbound
    rw [hrate] at hbound
    rw [weighted_row_eq hf, hp, hn]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_zero,
      Nat.cast_ofNat, zero_mul, sub_zero, add_zero]
    exact h.trans ((mul_le_mul_of_nonneg_left ha₁ (by norm_num : (0 : ℝ) ≤ 7 / 13)).trans
      (by simpa only [SelectedRow.row, SQ.val_ofNQ] using hbound))
  | word =>
    simp only [rowWitnessOK, hk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hp, hn⟩, hOK⟩ := hok
    have h := physical_pair_of_witness hP hcheck haPos ha₀ ha₁ (by decide) hOK (by
      intro y Y u v hy hu huv hv hbud _ _
      change _ ≤ Y * ((NQ.ofFrac 6 11).val : ℝ)
      rw [hrateSix]
      exact windowMass_pair_le_sixEleven hP h420 hy hu huv hv
        (by norm_num at hbud; exact hbud))
    rw [weighted_row_eq hf] at h ⊢
    simp only [SelectedRow.halfWord, SelectedRow.row, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil, add_zero, sub_zero, SQ.val_ofNQ, NQ.val_divNat, Rat.cast_div,
      Nat.cast_ofNat] at h
    rw [hp, hn]
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, sub_zero,
      SelectedRow.row, SQ.val_ofNQ]
    linarith only [h]
  | order i j =>
    simp only [rowWitnessOK, hk, decide_eq_true_eq] at hok
    obtain ⟨hij, _, hp, hn⟩ := hok
    rw [weighted_row_eq hf, hp, hn]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hdiff := hmon (sub_le_sub_left (mul_le_mul_of_nonneg_right hij' haPos.le) (79 / 280))
    have hcost : (0 : ℝ) ≤ r.row.cost00.val := by
      simp only [SelectedRow.row, SQ.val_ofNQ]
      exact_mod_cast NQ.val_nonneg r.cost
    exact (sub_nonpos.mpr hdiff).trans hcost

end Erdos361.Row1.FirstPlateau
