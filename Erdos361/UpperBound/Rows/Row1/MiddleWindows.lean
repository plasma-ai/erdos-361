module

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

/-! # Physical replay of the selected window rows -/

@[expose] public section

open Filter

namespace Erdos361.Row1

open Shared Erdos361.Certificates Certificates.MovingCells Certificates.Row1Middle

private theorem frac_val (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ((NQ.ofFrac n d).val : ℝ) = (n : ℝ) / d := by
  simp only [NQ.val_ofFrac n hd, Rat.cast_div, Rat.cast_natCast]

private theorem middleCutoff_val : (((79 / 280 : NQ).val : ℚ) : ℝ) = 79 / 280 := by
  change ((NQ.ofFrac 79 280).val : ℝ) = _
  norm_num [frac_val 79 (by decide : 0 < 280)]

private theorem nqOne_val : ((NQ.ofNat 1).val : ℝ) = 1 := by
  norm_num [NQ.val_ofNat]

private theorem sum_count_mul {bins : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i, bins ≤ i → f i = 0) (L : List ℕ) :
    (∑ i ∈ Finset.range bins, (L.count i : ℝ) * f i) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    have hcount (i : ℕ) : (((j :: L).count i : ℕ) : ℝ) * f i =
        (if i = j then f i else 0) + (L.count i : ℝ) * f i := by
      by_cases h : i = j
      · subst i
        simp [add_mul, add_comm]
      · simp [h, Ne.symm h]
    simp only [hcount, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    by_cases hj : j < bins
    · simp [hj]
    · simp [hj, hf j (le_of_not_gt hj)]

private theorem sum_list_range (f : ℕ → ℝ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private theorem weighted_row_eq {bins : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i, bins ≤ i → f i = 0) (r : SelectedRow) :
    (∑ i ∈ Finset.range bins, coeff r.row i * f i) = (r.pos.map f).sum - (r.neg.map f).sum := by
  unfold coeff SelectedRow.row
  simp only [sub_mul, Finset.sum_sub_distrib, sum_count_mul hf]

private theorem window_eq_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {c : ScaleCell}
    (hcheck : cellOK c.cell = true) (ha₀ : (c.lo.val : ℝ) ≤ a) {i : ℕ} (hi : c.bins ≤ i) :
    windowMass P a (79 / 280 - i * a) = 0 := by
  have hlo : (0 : ℝ) ≤ c.lo.val := by exact_mod_cast NQ.val_nonneg c.lo
  have hreach : (79 / 280 : ℝ) ≤ (c.bins + 1) * c.lo.val := by
    simpa only [ScaleCell.cell, middleCutoff_val] using cellOK_reach hcheck
  have hi' : (c.bins : ℝ) ≤ i := by exact_mod_cast hi
  have h := mul_le_mul (show (c.bins + 1 : ℝ) ≤ i + 1 by linarith) ha₀ hlo
    (by positivity : 0 ≤ (i : ℝ) + 1)
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  unfold windowMass
  rw [hz _ (by nlinarith), hz _ (by nlinarith), sub_self]

private theorem physical_pair_of_witness {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {c : ScaleCell} {r : SelectedRow}
    (hcheck : cellOK c.cell = true) (ha : 0 < a)
    (ha₀ : (c.lo.val : ℝ) ≤ a) (ha₁ : a ≤ c.hi.val)
    {m k i j : ℕ} {rate : NQ} (hm : 0 < m) (hOK : pairOK c r m k i j rate = true)
    (hcap : ∀ {y : ℕ → ℕ} {Y u v : ℝ}, IsActualPeriod U S y Y →
      0 ≤ u → u ≤ v → v ≤ 79 / 280 → (m : ℝ) * (u + v) ≤ 1 + Y →
      (k : ℝ) * c.lo.val ≤ Y →
      u + v ≤ 2 * (79 / 280 : ℝ) - (i + j : ℕ) * (c.lo.val : ℝ) →
      windowMass P Y u + windowMass P Y v ≤ Y * rate.val) :
    (∑ q ∈ Finset.range c.bins, coeff r.row q * windowMass P a (79 / 280 - q * a)) ≤
      (r.row.cost00.val : ℝ) := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at hOK
  obtain ⟨⟨⟨hk, hij, hj, hp, hn⟩, hreach⟩, hcost⟩ := hOK
  let s : ℝ := 79 / 280
  let y (n : ℕ) := k * leastPositive (S n)
  let Y : ℝ := k * a
  let u := s - j * a
  let v := s - i * a
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hreach' : (c.bins : ℝ) * c.hi.val ≤ s := by
    simpa only [s, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, middleCutoff_val] using cast_le hreach
  have hy : IsActualPeriod U S y Y := by
    refine ⟨Eventually.of_forall fun n => ?_, ?_, mul_pos hk' ha⟩
    · simpa only [y, Nat.nsmul_eq_mul] using (S n).nsmul_mem (leastPositive_mem (S n)) k
    · simpa only [y, Y, Nat.cast_mul, mul_div_assoc] using hP.scale.const_mul (k : ℝ)
  have hj' : (j : ℝ) ≤ c.bins := by exact_mod_cast hj.le
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hja : (j : ℝ) * a ≤ s :=
    (mul_le_mul hj' ha₁ ha.le (Nat.cast_nonneg c.bins)).trans hreach'
  have hu : 0 ≤ u := sub_nonneg.mpr hja
  have huv : u ≤ v := sub_le_sub_left (mul_le_mul_of_nonneg_right hij' ha.le) s
  have hvs : v ≤ s := sub_le_self _ (by positivity)
  let budget : ℝ := (1 + Y) / m
  let T : ℝ := min budget (u + v)
  have hYlo : (k : ℝ) * c.lo.val ≤ Y := mul_le_mul_of_nonneg_left ha₀ hk'.le
  have hT₀ : 0 ≤ T := le_min (by positivity : 0 ≤ budget) (add_nonneg hu (hu.trans huv))
  have htot : u + v ≤ 2 * s - (i + j : ℕ) * (c.lo.val : ℝ) := by
    have h := mul_le_mul_of_nonneg_left ha₀ (Nat.cast_nonneg (i + j))
    dsimp [u, v]
    push_cast at h ⊢
    linarith only [h]
  have htrim_eq : max 0 (u + v - T) = max 0 (u + v - budget) := by
    dsimp [T]
    rcases le_total budget (u + v) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, sub_self, max_eq_left (sub_nonpos.mpr h), max_self]
  have hw := windowMass_pair_le_with_trim hP hy hu huv hT₀
    (r := rate.val) (fun u' v' hu' huv' hv' ht' =>
      hcap hy hu' huv' (hv'.trans hvs) (by
        have ht'' := (le_div_iff₀ hm').mp (ht'.trans (min_le_left _ _))
        linarith) hYlo ((ht'.trans (min_le_right _ _)).trans htot))
  rw [htrim_eq] at hw
  have hrate : (0 : ℝ) ≤ rate.val := by exact_mod_cast NQ.val_nonneg rate
  have hYhi : Y * (rate.val : ℝ) ≤ (k * c.hi.val) * rate.val :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha₁ hk'.le) hrate
  have hdiff : u + v - budget ≤ (2 * s - (i + j : ℕ) * (c.lo.val : ℝ)) -
      (1 + (k : ℝ) * c.lo.val) / m := by
    have h₂ := div_le_div_of_nonneg_right (add_le_add (le_refl (1 : ℝ)) hYlo) hm'.le
    exact sub_le_sub htot h₂
  have hcost' := cast_le hcost
  simp only [pairCost, NQ.val_add, NQ.val_mul, NQ.val_nsmul, NQ.val_tsub, NQ.val_divNat,
    Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_max, Rat.cast_zero,
    nqOne_val, Rat.cast_div] at hcost'
  have hcut : (((79 / 140 : NQ).val : ℚ) : ℝ) = 2 * s := by
    change ((NQ.ofFrac 79 140).val : ℝ) = _
    norm_num [s, frac_val 79 (by decide : 0 < 140)]
  rw [hcut] at hcost'
  have hdiff' : max 0 (u + v - budget) ≤
      max (max (2 * s - (i + j : ℕ) * (c.lo.val : ℝ)) 0 -
        (1 + k * c.lo.val) / m) 0 := by
    rw [max_comm 0]
    apply max_le_max_right
    exact hdiff.trans (sub_le_sub_right (le_max_left _ _) _)
  have hpair : windowMass P Y u + windowMass P Y v ≤ (r.row.cost00.val : ℝ) := by
    refine (hw.trans (add_le_add hYhi hdiff')).trans ?_
    simpa only [SelectedRow.row, SQ.val_ofNQ, mul_comm (rate.val : ℝ)] using hcost'
  rw [weighted_row_eq (fun q hq => window_eq_zero hP hcheck ha₀ hq)]
  rw [hp, hn, List.map_append, List.sum_append, List.map_nil, List.sum_nil, sub_zero]
  simp only [List.map_map, Function.comp_apply, sum_list_range]
  have htel (j : ℕ) :
      (∑ q ∈ Finset.range k, windowMass P a (79 / 280 - (j + q : ℕ) * a)) =
        windowMass P Y (s - j * a) := by
    have hshift (q : ℕ) : (79 / 280 : ℝ) - (j + q : ℕ) * a = s - j * a - q * a := by
      push_cast
      dsimp [s]
      ring
    simpa only [hshift, windowMass, Y] using T3.sum_windowMass_range P a (s - j * a) k
  rw [htel i, htel j, add_comm]
  exact hpair

private theorem physical_saturated_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hex : 1 / 20 < P (79 / 280)) {c : ScaleCell} {r : SelectedRow}
    (hcheck : cellOK c.cell = true) (haPos : 0 < a) (ha₀ : (c.lo.val : ℝ) ≤ a) (ha₁ : a ≤ c.hi.val)
    {k i j : ℕ} {B : SatBands} (hpair : pairOK c r 2 k i j (1 / 2) = true)
    (hB : satBandsOK c.lo (saturatedBudget c k i j) B = true) :
    (∑ q ∈ Finset.range c.bins, coeff r.row q * windowMass P a (79 / 280 - q * a)) ≤
      (r.row.cost00.val : ℝ) := by
  obtain ⟨hell, ⟨bands⟩⟩ := satBands_of_checked hB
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

private theorem physical_pure_block {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {c : ScaleCell} {r : SelectedRow}
    (hcheck : cellOK c.cell = true) (haPos : 0 < a) (ha₀ : (c.lo.val : ℝ) ≤ a) (ha₁ : a ≤ c.hi.val)
    {h p d k i : ℕ} (hd : 0 < d) (hOK : pureBlockShapeOK c r h p d k i = true)
    (hcap : ∀ (y : ℕ → ℕ) (Y t : ℝ), IsActualPeriod U S y Y →
      Y = k * a → 0 < k → 0 ≤ t → (h : ℝ) * t ≤ 1 + Y →
      t ≤ 79 / 280 - i * (c.lo.val : ℝ) → t ≤ (highTuple c k i).top.val → (highTuple c k i).scale.val ≤ Y →
      windowMass P Y t ≤ (p / d : ℝ) * Y) :
    (∑ q ∈ Finset.range c.bins, coeff r.row q * windowMass P a (79 / 280 - q * a)) ≤
      (r.row.cost00.val : ℝ) := by
  simp only [pureBlockShapeOK, Bool.and_eq_true, decide_eq_true_eq] at hOK
  obtain ⟨⟨⟨⟨hk, hi, hp, hn⟩, hreach⟩, hbudget⟩, hcost⟩ := hOK
  let t : ℝ := 79 / 280 - i * a
  let Y : ℝ := k * a
  have hi' : (i : ℝ) ≤ c.bins := by exact_mod_cast hi.le
  have hreach' : (c.bins : ℝ) * c.hi.val ≤ 79 / 280 := by
    simpa only [NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, middleCutoff_val] using cast_le hreach
  have hia : (i : ℝ) * a ≤ 79 / 280 :=
    (mul_le_mul hi' ha₁ haPos.le (Nat.cast_nonneg _)).trans hreach'
  have ht : 0 ≤ t := sub_nonneg.mpr hia
  have hTL : t ≤ ((highTuple c k i).top.val : ℝ) := by
    have h := mul_le_mul_of_nonneg_left ha₀ (Nat.cast_nonneg i)
    simp only [highTuple, NQ.val_tsub, NQ.val_nsmul, Rat.cast_max, Rat.cast_mul,
      Rat.cast_sub, Rat.cast_zero, Rat.cast_natCast, middleCutoff_val]
    exact (sub_le_sub_left h _).trans (le_max_left _ _)
  have hYL : ((highTuple c k i).scale.val : ℝ) ≤ Y := by
    simpa only [highTuple, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, Y] using
      mul_le_mul_of_nonneg_left ha₀ (Nat.cast_nonneg k)
  have hbud := cast_le hbudget
  simp only [NQ.val_nsmul, NQ.val_add, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, nqOne_val] at hbud
  have hbud' : (h : ℝ) * t ≤ 1 + Y := by
    exact (mul_le_mul_of_nonneg_left hTL (Nat.cast_nonneg h)).trans
      (hbud.trans (add_le_add_right hYL 1))
  have hy : IsActualPeriod U S (fun n => k * leastPositive (S n)) Y := by
    have hx := leastPositive_actualPeriod hP haPos
    refine ⟨hx.mem.mono (fun n hn => ?_), ?_, by dsimp [Y]; positivity⟩
    · simpa only [smul_eq_mul] using (S n).nsmul_mem hn k
    · simpa only [Nat.cast_mul, mul_div_assoc, Y] using
        (tendsto_const_nhds (x := (k : ℝ))).mul hx.tendsto
  have hTRaw : t ≤ 79 / 280 - i * (c.lo.val : ℝ) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left ha₀ (Nat.cast_nonneg i)) _
  have h := hcap _ Y t hy rfl hk ht hbud' hTRaw hTL hYL
  have hcost' := cast_le hcost
  simp only [NQ.val_mul, NQ.val_nsmul, NQ.val_ofFrac _ hd, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast] at hcost'
  have hYhi : (p / d : ℝ) * Y ≤ (p / d : ℝ) * (k * (c.hi.val : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha₁ (Nat.cast_nonneg k)) (by positivity)
  have hw : windowMass P Y t ≤ (r.row.cost00.val : ℝ) := by
    simpa only [SelectedRow.row, SQ.val_ofNQ] using h.trans (hYhi.trans hcost')
  rw [weighted_row_eq (fun q hq => window_eq_zero hP hcheck ha₀ hq), hp, hn]
  simp only [List.map_map, Function.comp_apply, List.map_nil, List.sum_nil, sub_zero, sum_list_range]
  have hshift (q : ℕ) : (79 / 280 : ℝ) - (i + q : ℕ) * a = t - q * a := by
    push_cast
    dsimp [t]
    ring
  simp only [hshift, T3.sum_windowMass_range]
  exact hw

/-- The checked windows supply the physical rows of the middle replay. -/
theorem selectedMiddleRows (hquarter : QuarterPairPhaseCap) : SelectedMiddleRows := by
  intro U S P a hP h420 hex c hc ha₀ ha₁ r hr
  have hcutoff : ((NQ.ofFrac 79 280).val : ℝ) = 79 / 280 := middleCutoff_val
  have hbench : ((NQ.ofFrac 1 20).val : ℝ) = 1 / 20 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using frac_val 1 (by decide : 0 < 20)
  have hhigh (k i : ℕ) : ((highTuple c k i).bench.val : ℝ) < P (highTuple c k i).cutoff.val := by
    change ((NQ.ofFrac 1 20).val : ℝ) < P ((NQ.ofFrac 79 280).val : ℝ)
    rwa [hbench, hcutoff]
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
    obtain ⟨hshape, htuple⟩ := Bool.and_eq_true_iff.mp hok
    refine physical_pure_block hP hcheck haPos ha₀ ha₁ (by decide) hshape ?_
    intro _ Y t _ hYeq hk ht hbud _ hT hY
    subst Y
    refine le_trans (windowMass_le_sharpPower hP h420 haPos T4Generator.highCases5_ok (by decide)
      htuple hk ht hbud hT hY (hhigh k i)) (by rw [mul_comm])
  | highPower5 k i =>
    rw [rowWitnessOK, hk] at hok
    obtain ⟨hshape, htuple⟩ := Bool.and_eq_true_iff.mp hok
    refine physical_pure_block hP hcheck haPos ha₀ ha₁ (by decide) hshape ?_
    intro _ Y t _ hYeq hk ht hbud _ hT hY
    subst Y
    refine le_trans (Row19.windowMass_le_highRate hP h420 haPos T4Generator.highCases5_ok (by decide)
      htuple hk ht hbud hT hY (hhigh k i)) (by rw [mul_comm])
  | highPower6 k i =>
    rw [rowWitnessOK, hk] at hok
    obtain ⟨hshape, htuple⟩ := Bool.and_eq_true_iff.mp hok
    refine physical_pure_block hP hcheck haPos ha₀ ha₁ (by decide) hshape ?_
    intro _ Y t _ hYeq hk ht hbud _ hT hY
    subst Y
    refine le_trans (Row19.windowMass_le_highRate hP h420 haPos T4Generator.highCases6_ok (by decide)
      htuple hk ht hbud hT hY (hhigh k i)) (by rw [mul_comm])
  | strongerFourth p q k i =>
    simp only [rowWitnessOK, hk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hshape, hq, hrate⟩, hfourth⟩ := hok
    refine physical_pure_block hP hcheck haPos ha₀ ha₁ hq hshape ?_
    intro y Y t hy _ _ ht hbud hT _ hY
    have hrate' : (13 / 51 : ℝ) ≤ (p : ℝ) / q := by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).mpr hrate
    exact windowMass_le_strongerFourth hP h420 hy hq hrate' ht
      (by norm_num at hbud; exact hbud) (NQ.val_nonneg _) ha₀ hT
      (by simpa only [highTuple, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast] using hY) hfourth hex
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
    · have htop := topTriplePhaseCap hP h420 hex (leastPositive_actualPeriod hP haPos) haEarly le_rfl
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
  | saturatedFourth k i B =>
    simp only [rowWitnessOK, hk, Bool.and_eq_true] at hok
    have h := physical_saturated_pair hP h420 hex hcheck haPos ha₀ ha₁ hok.1 hok.2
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


end Erdos361.Row1
