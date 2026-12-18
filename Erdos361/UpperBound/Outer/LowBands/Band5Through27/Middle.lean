module

public import Erdos361.Certificates.LowBandsResidual.Band5CellData27
public import Erdos361.UpperBound.Outer.LowBands.Band5Through27.Residual
import Erdos361.UpperBound.Outer.LowBands.Band5Through27.Terminal
import Erdos361.Certificates.LowBandsResidual.WordThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Band-five positive scales through order 27 -/

@[expose] public section

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real real_top real_baseline sumQ real_sumQ profileOK_sound)
open Certificates.BandsCoupled (Word Spec gq grid gridUp mixedBound lt_real real_nonneg
  real_add real_mul real_nsmul real_tsub real_gq)

private theorem band5_pair_le_through27 {c : Band5TerminalCell} {fixed : Bool} {w : Word} {a : ℝ}
    {mass : ℕ → ℝ}
    (hw : wordLE 420 28 profile5Through27 (band5TopCap fixed) (band5StripCap fixed) c.pairGeometry w = true)
    (hf : ⌊bandJoin 5 / a⌋₊ = c.rows) (ha : 0 < a) (hlo : real c.lo < a)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass) (hmix : ScalarMixedRows 5 420 28 a mass) :
    mass w.first + mass w.second ≤ a * real (gq w.bound) := by
  have ht₀ : 0 < bandJoin 5 := by norm_num [bandJoin, bandBaseline]
  have hrows : (c.rows : ℝ) * a ≤ bandJoin 5 := by
    have h := Nat.floor_le (div_nonneg ht₀.le ha.le)
    rwa [hf, le_div_iff₀ ha] at h
  obtain ⟨hP, hL, _⟩ := profileOK_sound profile5Through27_ok
  have hrow (i : ℕ) (hi : i + 1 < c.rows) :
      mass i ≤ a * real (frozenDensity profile5Through27 (band5TopCap fixed) c.lo i) := by
    have hiR : (i : ℝ) ≤ c.rows := by exact_mod_cast (show i ≤ c.rows by omega)
    have hx : (i : ℝ) * real c.lo ≤ bandJoin 5 :=
      (mul_le_mul hiR hlo.le (real_nonneg _) (by positivity)).trans hrows
    rw [real_frozenDensity (p := profile5Through27) hx]
    exact mass_le_frozenDensity (real_nonneg _) ha hlo.le hP hL hm (by rwa [hf])
  simp only [wordLE, Band5TerminalCell.pairGeometry, Bool.and_eq_true, Nat.blt_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨h12, h2M⟩, hr⟩, hu⟩, hbud⟩, hord⟩, htail⟩ := hw
  have hbudget : (w.r : ℝ) * (bandJoin 5 - w.first * a) +
      w.u * (bandJoin 5 - w.second * a) < 1 + a := by
    have h := lt_real hbud
    simp only [real_add, real_nsmul, real_tsub, real_top, show profile5Through27.index = 5 from rfl] at h
    have hgeom (i : ℕ) : bandJoin 5 - i * a ≤ max (bandJoin 5 - i * real c.lo) 0 :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le (Nat.cast_nonneg i)) _).trans (le_max_left _ _)
    rw [show real (NQ.ofNat 1) = 1 by simp [real, NQ.val_ofNat]] at h
    linarith only [h, hlo, mul_le_mul_of_nonneg_left (hgeom w.first) (Nat.cast_nonneg w.r),
      mul_le_mul_of_nonneg_left (hgeom w.second) (Nat.cast_nonneg w.u)]
  obtain ⟨d, j, j', hd, hdm, hj, hjd, hj', hj'd, hrank, hX, hY, hhalf⟩ :=
    hmix w.first w.second w.r w.u h12 (by rwa [hf]) hr hu hbudget
  have hgrid (i : ℕ) (hi : i + 1 < c.rows) : mass i ≤
      a * (gridUp (frozenDensity profile5Through27 (band5TopCap fixed) c.lo i) : ℝ) / grid := by
    rw [mul_div_assoc]
    exact (hrow i hi).trans (mul_le_mul_of_nonneg_left
      (Certificates.BandsCoupled.real_le_gridUp _) ha.le)
  have hcap (i : ℕ) (hi : i + 1 < c.rows) (j₁ : ℕ) :
      mass i ≤ a * (Spec.scalar (band5TopCap fixed) (band5StripCap fixed)).dens d j₁ := by
    have hiR : (i : ℝ) ≤ c.rows := by exact_mod_cast (show i ≤ c.rows by omega)
    have hx : (i : ℝ) * real c.lo ≤ bandJoin 5 :=
      (mul_le_mul hiR hlo.le (real_nonneg _) (by positivity)).trans hrows
    have h := hrow i hi
    rw [real_frozenDensity (p := profile5Through27) hx] at h
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
  rw [real_gq, ← mul_div_assoc]
  rcases lt_or_ge d mixedBound with hdo | hdo
  · exact Certificates.BandsCoupled.word_enum_of_threshold (J := 28)
      ha (hgrid _ (by omega)) (hgrid _ h2M) (hnn _) (hnn _) hr hu hj hj' hrank hX hY hd hdm hjd hj'd
      hhalf (fun j₁ _ _ => hcap _ (by omega) j₁) (fun j₂ _ _ => hcap _ h2M j₂) hdo hord
  · exact Certificates.BandsCoupled.word_tail ha (hgrid _ (by omega)) (hgrid _ h2M) (hnn _) (hnn _)
      hr hu hj hj' hrank hX hY hdo htail

private theorem band5_sum_rows_le {mass cap : ℕ → ℝ} :
    ∀ {slots : List ℕ}, (∀ i ∈ slots, mass i ≤ cap i) →
      (slots.map mass).sum ≤ (slots.map cap).sum := by
  intro slots
  induction slots with
  | nil => simp
  | cons i slots ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem band5_sum_words_le {mass : ℕ → ℝ} {upper : ℝ} :
    ∀ {words : List Word},
      (∀ w ∈ words, mass w.first + mass w.second ≤ upper * real (gq w.bound)) →
      ((band5PairSlots27 words).map mass).sum ≤ upper * real (sumQ (words.map fun w => gq w.bound)) := by
  intro words
  induction words with
  | nil => simp [band5PairSlots27, sumQ, real, NQ.val_ofNat]
  | cons w words ih =>
    intro hw
    have hhead := hw w List.mem_cons_self
    have htail := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hslots : band5PairSlots27 (w :: words) =
        [w.first, w.second] ++ band5PairSlots27 words := by
      simp only [band5PairSlots27, List.flatMap_cons]
    rw [hslots]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, sumQ, real_add, mul_add]
    exact add_le_add hhead htail

private theorem band5_word_cover_le_through27 {c : Band5TerminalCell} {fixed : Bool}
    {slots : List ℕ} {words : List Word}
    {a : ℝ} {mass : ℕ → ℝ}
    (hc : c.check = true) (hok : band5WordCoverOK27 c fixed slots words = true)
    (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi) (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass) (hmix : ScalarMixedRows 5 420 28 a mass)
    (hslots : ∀ i ∈ slots, i < c.rows) :
    (slots.map mass).sum ≤ real (band5WordCoverCap27 c fixed slots words) := by
  simp only [band5WordCoverOK27, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hperm, hwords⟩ := hok
  have hf := band5Terminal_floor hc ha hlo hhi
  have hpairs : ((band5PairSlots27 words).map mass).sum ≤
      real c.hi * real (sumQ (words.map fun w => gq w.bound)) := by
    apply band5_sum_words_le
    intro w hw
    have hword := List.all_eq_true.mp hwords w hw
    exact (band5_pair_le_through27 hword hf ha hlo hnn hm hmix).trans
      (mul_le_mul_of_nonneg_right hhi (real_nonneg _))
  have hrest : ((band5UnpairedSlots27 slots words).map mass).sum ≤
      real (sumQ ((band5UnpairedSlots27 slots words).map (band5FrozenRowCapThrough27 c fixed))) := by
    rw [real_sumQ, List.map_map]
    exact band5_sum_rows_le fun i hi =>
      band5_frozen_row_le_through27 hc ha hlo hhi hm (hslots i (List.mem_filter.mp hi).1)
  have hsum := (hperm.map mass).sum_eq
  simp only [List.map_append, List.sum_append] at hsum
  rw [band5WordCoverCap27, real_add, real_mul]
  linarith only [hrest, hpairs, hsum]

/-- Every checked cell bounds the corrected mass of all its rows. -/
theorem band5_checked_cell_le_through27 {c : Band5Cell27} {fixed : Bool} {a : ℝ} {D : ℕ}
    {mass : ℕ → ℝ}
    (hc : c.check fixed = true) (ha : 0 < a) (hlo : real c.cell.lo < a) (hhi : a ≤ real c.cell.hi)
    (hnn : ∀ j, 0 ≤ mass j)
    (hmodel : ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27
      (real (band5TopCap fixed)) (real (band5StripCap fixed)) mass)
    (hterminal : ScalarTerminalMixedRows 5 420 28 D a mass)
    (hmixed : ScalarMixedRows 5 420 28 a mass)
    (hdonor : ∀ d ∈ band5DonorFloors, real d.cell.lo < a → a ≤ real d.cell.hi →
      mass (d.cell.rows - 1) ≤ real d.floor) :
    (∑ j ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass j) ≤ bandBaseline 5 := by
  cases hp : c.proof with
  | plain =>
    simp only [Band5Cell27.check, hp, Bool.and_eq_true] at hc
    exact band5_terminal_plain_le_through27 hc.1 hc.2 ha hlo hhi hmodel
  | terminal w =>
    simp only [Band5Cell27.check, hp, Bool.and_eq_true] at hc
    exact band5_terminal_word_le_through27 hc.1 hc.2 ha hlo hhi hterminal hnn hmodel
  | pair coeff small large tail choices words =>
    simp only [Band5Cell27.check, hp, Bool.and_eq_true] at hc
    exact wordCell_cover_of_threshold (J := 28) profile5Through27_ok (by decide) hc.2
      ha hlo hhi hnn hmodel hmixed
  | pairs words =>
    simp only [Band5Cell27.check, hp, Bool.and_eq_true] at hc
    have hsum := band5_word_cover_le_through27 hc.1 hc.2.1 ha hlo hhi hnn hmodel hmixed
      (fun _ hi => List.mem_range.mp hi)
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at hsum
    rw [band5Terminal_floor hc.1 ha hlo hhi, ← real_baseline]
    exact hsum.trans (le_real hc.2.2)
  | mixedTerminal w words =>
    simp only [Band5Cell27.check, hp, Bool.and_eq_true] at hc
    have hsum := band5_word_cover_le_through27 hc.1 hc.2.1 ha hlo hhi hnn hmodel hmixed
      (fun _ hi => (List.mem_range.mp (List.mem_filter.mp hi).1).trans_le (Nat.sub_le _ _))
    have hslots : (band5TerminalSlots27 c.cell w).toFinset =
        (Finset.range (c.cell.rows - 1)).erase w.earlier := by
      ext i
      simp [band5TerminalSlots27, ← Bool.not_eq_true, Nat.beq_eq, and_comm]
    have hnslots : (band5TerminalSlots27 c.cell w).Nodup := List.nodup_range.filter _
    rw [← List.sum_toFinset _ hnslots, hslots] at hsum
    have hrows : 0 < c.cell.rows := by
      have hgeom := hc.1
      simp only [Band5TerminalCell.check, Bool.and_eq_true, Nat.blt_eq] at hgeom
      exact hgeom.1.1.1
    have hlast := band5_frozen_row_le_through27 hc.1 ha hlo hhi hmodel
      (show c.cell.rows - 1 < c.cell.rows by omega)
    exact band5_terminal_word_le_through27_of_caps hc.1 hc.2.2 hlast hsum ha hlo hhi hterminal hnn hmodel
  | donor index w =>
    cases hrecord : band5DonorFloors[index]? with
    | none => simp [Band5Cell27.check, hp, hrecord] at hc
    | some d =>
      simp only [Band5Cell27.check, hp, hrecord, Bool.and_eq_true, Nat.beq_eq] at hc
      obtain ⟨hcell, ⟨⟨hrows, hdlo⟩, hdhi⟩, hw⟩ := hc
      have hmass := hdonor d (List.mem_of_getElem? hrecord) ((le_real hdlo).trans_lt hlo)
        (hhi.trans (le_real hdhi))
      exact band5_terminal_word_le_through27_of_lastCap hcell hw
        (by rw [hrows]; exact hmass) ha hlo hhi hterminal hnn hmodel

/-- The certified positive-scale row comparison needs half fullness only through order 27. -/
theorem band5_middle_through27 : Band5MiddleThrough27 := by
  intro fixed D a mass ha ha' hnn hmodel hterminal hmixed hdonor
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 1 / 672).trans ha
  obtain ⟨c, _, hlo, hhi, hc⟩ := band5Cell27_cover fixed ha ha'
  exact band5_checked_cell_le_through27 hc ha₀ hlo hhi hnn hmodel hterminal hmixed hdonor

theorem band5_residual_through27 : Band5ResidualThrough27 :=
  band5_residual_through27_of_middle band5_middle_through27

end Erdos361
