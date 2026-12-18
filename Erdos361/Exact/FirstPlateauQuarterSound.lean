module

public import Erdos361.Exact.FirstPlateauQuarterChecks

public import Erdos361.UpperBound.Rows.Row1.QuarterPairReplay
import all Erdos361.UpperBound.Rows.Row1.QuarterPairReplay
import Erdos361.Certificates.Dense.Sound
import Erdos361.Certificates.Dual
import Erdos361.Certificates.Kernel
public import Erdos361.Certificates.Row0FixedTop.Sound
import Erdos361.Certificates.Row0Missing13.CensusBounds
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict width comparisons for quarter pairs -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row1.QuarterPairReplay.FirstPlateau

open Certificates (nat_lor)
open Certificates.Row0Missing13.CensusKernel
open Certificates.Row0FixedTop (rootSums rootSums_represents)

theorem dualOK_sound {e b active : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} {dual : Dual} (hD : Represents sums D)
    (hw : QuarterPairWidths (b : ZMod e) D (decode e active) z μ)
    (hok : dualOK e b sums active dual = true) : ∑ r, μ r < (e : ℝ) / 20 := by
  classical
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hrows, hload⟩, hslope⟩, hbound⟩ := hok
  let g (r : ℕ) := μ (r : ZMod e)
  let T := (0 :: labels e active).toFinset
  have hsum := Certificates.sum_le_of_dual_finset dual T (fun p => (p.2 : ℝ))
    (fun p r => (p.1.labels.count r : ℝ))
    (fun p => (p.1.intercept : ℝ) + (p.1.slope : ℝ) * z)
    g (fun r _ => hw.nonneg r)
    (fun p hp => by exact_mod_cast (hrows p hp).1)
    (fun p hp => by
      obtain ⟨hsub, hrow⟩ := row_bound hD hw (hrows p hp).2
      rw [← Certificates.Dense.sum_map_eq_sum_count hsub]
      exact hrow)
    (fun r hr => by
      have h := Rat.cast_le (K := ℝ).mpr (hload r (List.mem_toFinset.mp hr))
      simpa only [Rat.cast_one, Rat.cast_list_sum, List.map_map, Function.comp_def,
        Rat.cast_mul, Rat.cast_natCast] using h)
  rw [sum_affine] at hsum
  rw [sum_cast_labels μ hw.absent]
  have hboundR : (((dual.map fun p => p.2 * p.1.intercept).sum : ℚ) : ℝ) < (e : ℝ) / 20 := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hbound
  have hslopeR : (((dual.map fun p => p.2 * p.1.slope).sum : ℚ) : ℝ) ≤ 0 := by
    exact_mod_cast hslope
  linarith only [hsum, hboundR, mul_nonpos_of_nonpos_of_nonneg hslopeR hw.gap.1]

theorem widthOK_sound {e b active pool : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hD : Represents sums D)
    (hw : QuarterPairWidths (b : ZMod e) D (decode e active) z μ)
    (hzero : (0 : ZMod e) ∉ decode e active)
    (hsub : ∀ r < e, active.testBit r = true → pool.testBit r = true)
    (hok : widthOK e b sums pool = true) :
    ∑ r, μ r < (e : ℝ) / 20 := by
  classical
  have hcell : ∃ i : ℕ, i < 5 ∧ (i : ℝ) / 20 ≤ z ∧ z ≤ ((i : ℝ) + 1) / 20 := by
    by_cases h₀ : z ≤ 1 / 20
    · exact ⟨0, by decide, by simpa using hw.gap.1, by simpa using h₀⟩
    by_cases h₁ : z ≤ 2 / 20
    · exact ⟨1, by decide, by linarith, by linarith⟩
    by_cases h₂ : z ≤ 3 / 20
    · exact ⟨2, by decide, by linarith, by linarith⟩
    by_cases h₃ : z ≤ 4 / 20
    · exact ⟨3, by decide, by linarith, by linarith⟩
    exact ⟨4, by decide, by linarith, by linarith [hw.gap.2]⟩
  obtain ⟨i, hi, hlo, hhi⟩ := hcell
  have hcheck : cutoff - (i : ℚ) / 40 +
      ((labels e pool).map (oneLabelWidth e b sums i)).sum < (e : ℚ) / 20 :=
    of_decide_eq_true (List.all_eq_true.mp hok i (List.mem_range.mpr hi))
  have hchecked : (79 / 280 : ℝ) - (i : ℝ) / 40 +
      ((labels e pool).map (fun r => (oneLabelWidth e b sums i r : ℝ))).sum < (e : ℝ) / 20 := by
    have h := Rat.cast_lt (K := ℝ).mpr hcheck
    simpa [cutoff, Rat.cast_list_sum, List.map_map, Function.comp_def] using h
  have hzero' : 0 ∉ labels e active := by
    intro h
    exact hzero (by
      simpa only [Nat.cast_zero] using (natCast_mem_decode (NeZero.pos e)).mpr (List.mem_filter.mp h).2)
  have hactive : (labels e active).toFinset ⊆ (labels e pool).toFinset := by
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hr₁, hsub r (List.mem_range.mp hr₁) hr₂⟩)
  have hnd (x : ℕ) : (labels e x).Nodup := List.nodup_range.filter _
  have hsingle (r : ℕ) (hr : r ∈ (labels e active).toFinset) :
      μ (r : ZMod e) ≤ (oneLabelWidth e b sums i r : ℝ) := by
    obtain ⟨hr₁, hr₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
    exact oneLabelWidth_sound hD hw hhi (List.mem_range.mp hr₁) hr₂
  have hsum : ∑ r ∈ (labels e active).toFinset, μ (r : ZMod e) ≤
      ((labels e pool).map (fun r => (oneLabelWidth e b sums i r : ℝ))).sum := by
    rw [← List.sum_toFinset _ (hnd pool)]
    refine (Finset.sum_le_sum hsingle).trans (Finset.sum_le_sum_of_subset_of_nonneg hactive ?_)
    intro r _ _
    exact Rat.cast_nonneg.mpr (le_max_left _ _)
  rw [sum_cast_labels μ hw.absent, List.toFinset_cons, Finset.sum_insert (by simpa using hzero')]
  push_cast
  linarith only [hw.zero, hlo, hsum, hchecked]

private theorem prefixOK_sound {e b active : ℕ} [NeZero e] {sums : Sums}
    {D : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hD : Represents sums D)
    (hw : QuarterPairWidths (b : ZMod e) D (decode e active) z μ)
    (hzero : (0 : ZMod e) ∉ decode e active)
    (hmiss : (b : ZMod e) ∉ D + insert 0 (decode e active) + insert 0 (decode e active))
    (small : ℕ → Bool) (hsmall : ∀ m, small m = widthOK e b sums m) :
    ∀ (pending : List ℕ) (chosen : ℕ), (∀ r ∈ pending, r < e) →
      decode e chosen ⊆ decode e active →
      (∀ r < e, active.testBit r = true → chosen.testBit r = true ∨ r ∈ pending) →
      prefixOK e b sums small chosen pending = true → ∑ r, μ r < (e : ℝ) / 20 := by
  intro pending
  induction pending with
  | nil =>
    intro chosen _ hc hp hok
    have hsub (r : ℕ) (hr : r < e) (ha : active.testBit r = true) : chosen.testBit r = true :=
      (hp r hr ha).resolve_right (by simp)
    simp only [prefixOK, Bool.or_eq_true] at hok
    rcases hok with h | h
    · exact widthOK_sound hD hw hzero hsub (hsmall chosen ▸ h)
    · have hsame : decode e chosen = decode e active := le_antisymm hc (fun r hr =>
        mem_decode.mpr (hsub r.val r.val_lt (mem_decode.mp hr)))
      rw [← hsame] at hw
      exact dualOK_sound hD hw h
  | cons r rs ih =>
    intro chosen hrange hc hp hok
    have hr := hrange r List.mem_cons_self
    have hrs (q : ℕ) (hq : q ∈ rs) := hrange q (List.mem_cons_of_mem r hq)
    simp only [prefixOK, Bool.or_eq_true, Bool.and_eq_true] at hok
    rcases hok with h | ⟨hskip, hnext⟩
    · apply widthOK_sound hD hw hzero _ (hsmall _ ▸ h)
      intro q hq ha
      rw [nat_lor, Nat.testBit_or, Bool.or_eq_true]
      rcases hp q hq ha with hp | hp
      · exact Or.inl hp
      · right
        apply (natCast_mem_decode hq).mp
        rw [decode_maskOf _ hrange]
        exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp)
    · cases hbit : active.testBit r with
      | false =>
        refine ih chosen hrs hc (fun q hq ha => ?_) hskip
        rcases hp q hq ha with hchosen | hp
        · exact Or.inl hchosen
        · rcases List.mem_cons.mp hp with rfl | h
          · simp [hbit] at ha
          · exact Or.inr h
      | true =>
        have hcomp := compatible_of_omission hD hr hbit hc hmiss
        have htake := hnext.resolve_left (by simp [hcomp])
        refine ih (Nat.lor chosen (bit r)) hrs ?_ (fun q hq ha => ?_) htake
        · rw [decode_or, decode_bit hr]
          exact Finset.union_subset hc (Finset.singleton_subset_iff.mpr
            ((natCast_mem_decode hr).mpr hbit))
        · rcases hp q hq ha with hchosen | hp
          · exact Or.inl (by simp [Nat.testBit_or, hchosen])
          · rcases List.mem_cons.mp hp with rfl | h
            · exact Or.inl (by simp [Nat.testBit_or, bit_eq])
            · exact Or.inr h


private theorem checkPrefixes_sound {e b : ℕ} [NeZero e] {sums : Sums}
    {D T : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hD : Represents sums D)
    (hT : (0 : ZMod e) ∉ T)
    (hmiss : (b : ZMod e) ∉ D + insert 0 T + insert 0 T)
    (hw : QuarterPairWidths (b : ZMod e) D T z μ)
    (hok : checkPrefixes e b sums = true) : ∑ r, μ r < (e : ℝ) / 20 := by
  classical
  let mask := maskOf ((T.image ZMod.val).toList)
  have hlt (r : ℕ) (hr : r ∈ (T.image ZMod.val).toList) : r < e := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hr)
    exact r.val_lt
  have hmask : decode e mask = T := by
    rw [decode_maskOf _ hlt, Finset.toList_toFinset, Finset.image_image]
    simp only [Function.comp_def, ZMod.natCast_zmod_val, Finset.image_id']
  rw [← hmask] at hT hmiss hw
  have hchosen : decode e 0 ⊆ decode e mask := by simp [decode_zero]
  refine prefixOK_sound hD hw hT hmiss _ (fun _ => rfl) _ 0 ?_ hchosen ?_ hok
  · intro r hr
    have hrange : r ∈ List.range' 1 (e - 1) := (List.mem_filter.mp hr).1
    have h : r < 1 + (e - 1) := (List.mem_range'_1.mp hrange).2
    have he : 0 < e := NeZero.pos e
    omega
  · intro r hr hmem
    right
    have hr₀ : r ≠ 0 := fun h => by
      subst r
      exact hT (by simpa only [Nat.cast_zero] using (natCast_mem_decode (NeZero.pos e)).mpr hmem)
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩,
      compatible_of_omission hD hr hmem hchosen hmiss⟩


theorem tailOK_sound {e b size : ℕ} [NeZero e] (hb : b < e)
    {D T : Finset (ZMod e)} {z : ℝ} {μ : ZMod e → ℝ} (hcard : D.card = size)
    (hmiss : (b : ZMod e) ∉ power 4 D) (hT : (0 : ZMod e) ∉ T)
    (hmissT : (b : ZMod e) ∉ D + insert 0 T + insert 0 T)
    (hw : QuarterPairWidths (b : ZMod e) D T z μ) :
    ∀ (fuel : ℕ) (sums : Sums) (start : ℕ) (A : Finset (ZMod e)),
      tailOK e b size fuel sums start = true → Represents sums A →
      (∀ r ∈ A, r.val < start) → A ⊆ D → (∀ r ∈ D, r ∉ A → start ≤ r.val) →
      ∑ r, μ r < (e : ℝ) / 20 := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro sums start A h
    simp [tailOK] at h
  | succ fuel ih =>
    intro sums start A h hA hlt hAD hstart
    have hAcard : A.card = rank e sums.one := by rw [← hA.one, card_decode]
    by_cases hr : rank e sums.one = size
    · have hAD' : A = D := Finset.eq_of_subset_of_card_le hAD (by rw [hcard, hAcard, hr])
      subst A
      exact checkPrefixes_sound hA hT hmissT hw (by simpa only [tailOK, ite_eq_left hr] using h)
    · simp only [tailOK, ite_eq_right hr] at h
      have hQ : (D.filter (· ∉ A)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
        have hDA : D ⊆ A := fun r hr => by simpa using hempty hr
        exact hr (by rw [← hAcard, le_antisymm (Finset.card_le_card hAD)
          (Finset.card_le_card hDA), hcard])
      obtain ⟨r, hrQ, hrmin⟩ := Finset.exists_min_image _ ZMod.val hQ
      obtain ⟨hrD, hrA⟩ := Finset.mem_filter.mp hrQ
      have hrl := hstart r hrD hrA
      have hrmem : r.val ∈ List.range' start (e - start) :=
        List.mem_range'_1.mpr ⟨hrl, by have := r.val_lt; omega⟩
      have hstep := List.all_eq_true.mp h r.val hrmem
      have hA' := hA.extend r.val_lt
      rw [ZMod.natCast_zmod_val] at hA'
      have hsub : insert r A ⊆ D := Finset.insert_subset_iff.mpr ⟨hrD, hAD⟩
      have hfour : (extend e sums r.val).four.testBit b = false := by
        by_contra hc
        have hm := (natCast_mem_decode hb).mpr (Bool.eq_true_of_not_eq_false hc)
        rw [hA'.four] at hm
        exact hmiss (power_mono hsub 4 hm)
      simp only [hfour, Bool.false_or] at hstep
      refine ih _ _ (insert r A) hstep hA' ?_ hsub ?_
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · omega
        · have := hlt q hq
          omega
      · intro q hqD hqA
        have hqA' : q ∉ A := fun h' => hqA (Finset.mem_insert_of_mem h')
        have hle := hrmin q (Finset.mem_filter.mpr ⟨hqD, hqA'⟩)
        have hne : r.val ≠ q.val := fun h' =>
          hqA (Finset.mem_insert.mpr (Or.inl (ZMod.val_injective e h').symm))
        exact Nat.succ_le_of_lt (lt_of_le_of_ne hle hne)

end Erdos361.Row1.QuarterPairReplay.FirstPlateau
