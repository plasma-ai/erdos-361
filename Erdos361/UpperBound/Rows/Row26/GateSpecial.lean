module

public import Erdos361.UpperBound.Rows.Row26.GateOrdinary
public import Erdos361.Certificates.Row26Doubled.Special
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: physical widths at the special orders of the moving doubled gate

The census of `Erdos361/Certificates/Row26Doubled/Special.lean` prices each occupied label of a
special quotient (`9, 13, 17, 19`) by an integer width in units of `1/Q`. This file proves that
the scaled mass of each label is at most that width at any cutoff `s ≤ 7/23`, as anchor A15 does
at `921/3080` (`Anchors/A15/DoubledExceptionalWidths.lean`), and that a census leaf, either
within the budget or closed by a loss word, bounds the profile at `s` by `3/55`
(`profile_le_of_special_cases`; A15's `profile_le_of_exceptional_doubled_tail_cases`).
-/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.Row26

open Shared T6 A15 Certificates.Row26Doubled

/-- Read a complementary tail label from the integer residue test. -/
theorem tailHit_iff {e b x : ℕ} {T : List ℕ} :
    tailHit e b T x = true ↔ ∃ t ∈ T, (x + t) % e = b := by
  rw [tailHit, List.any_eq_true]
  exact exists_congr fun t => and_congr_right fun _ => beq_iff_eq

/-- Transfer a checked integer residue hit into the quotient. -/
theorem cast_sum_hits {e b x t : ℕ} (h : (x + t) % e = b) :
    (x : ZMod e) + (t : ZMod e) = (b : ZMod e) := by
  rw [← Nat.cast_add, ← ZMod.natCast_mod, h]

private theorem positive_find_getD {L : List ℕ} {p : ℕ → Bool}
    (hp : 0 < (L.find? p).getD 0) : (L.find? p).getD 0 ∈ L ∧ p ((L.find? p).getD 0) := by
  cases h : L.find? p with
  | none => simp [h] at hp
  | some k => exact ⟨List.mem_of_find?_eq_some h, (List.find?_eq_some_iff_append.mp h).1⟩

private theorem budget_div_cast {h : ℕ} (hh : 0 < h) (hmax : h ≤ 22) :
    ((budgetUnits / h : ℕ) : ℝ) = unitScale * ((2993 / 5720) / h) := by
  have hdvd : h ∣ budgetUnits := by interval_cases h <;> decide +kernel
  rw [Nat.cast_div hdvd (by exact_mod_cast hh.ne'), budgetUnits_cast]
  ring

private theorem reciprocal_cast {h : ℕ} (hh : 0 < h) (hmax : h ≤ 22) :
    ((unitScale / h : ℕ) : ℝ) = unitScale * (1 / h) := by
  have hdvd : h ∣ unitScale := by interval_cases h <;> decide +kernel
  rw [Nat.cast_div hdvd (by exact_mod_cast hh.ne')]
  ring

private theorem sub_le_cast_sub (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  have h : (x : ℝ) ≤ (y : ℝ) + ((x - y : ℕ) : ℝ) :=
    by exact_mod_cast (show x ≤ y + (x - y) by omega)
  linarith only [h]

/-- Every label width is at most the cutoff. -/
theorem labelWidth_le_cutoff (e b : ℕ) (T A : List ℕ) (r : ℕ) :
    labelWidth e b T A r ≤ cutoffUnits := by
  unfold labelWidth
  have h : min (cutoffUnits - labelFloor e b T r) (pureWidth e b r (labelFloor e b T r)) ≤
      cutoffUnits := (min_le_left _ _).trans (Nat.sub_le _ _)
  split_ifs
  · exact (min_le_left _ _).trans h
  · exact h

/-- A repeated occupied label pays the complementary tail budget when it hits the target. -/
theorem repetition_height {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s H : ℝ} {e u b r t k : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s e u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H)
    (hbudget : (2993 / 5720 : ℝ) ≤ 1 - H)
    (htail : ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hr : r ∈ E) (hh : (k * r + t) % e = b) : (2993 / 5720 : ℝ) ≤ (k : ℝ) * D.height r := by
  have hres : (∑ _ : Fin k, (r : ZMod e)) + (t : ZMod e) = (b : ZMod e) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul] using (cast_sum_hits hh : ((k * r : ℕ) : ZMod e) + (t : ZMod e) = (b : ZMod e))
  exact hbudget.trans (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      first_word_ge_of_tail D hP hu hH htail hb (fun _ : Fin k => r) (fun _ => hr) hres)

private theorem floor_le_scaled_height {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e u b r : ℕ} {E : Finset ℕ} {T : List ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (ha : (133 / 5720 : ℝ) ≤ a) (he : e ≤ 19)
    (hbudget : (2993 / 5720 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e)) (hr : r ∈ E) :
    (labelFloor e b T r : ℝ) ≤ (unitScale : ℝ) * D.height r := by
  let k := tailMultiplicity e b T r
  change (max minimumUnits (budgetUnits / k) : ℕ) ≤ (unitScale : ℝ) * D.height r
  rw [Nat.cast_max, minimumUnits_cast]
  have hheight := first_height_ge_minimum D hP hr
  refine max_le (mul_le_mul_of_nonneg_left (ha.trans hheight) unitScale_pos.le) ?_
  by_cases hk : k = 0
  · rw [hk, Nat.div_zero, Nat.cast_zero]
    exact mul_nonneg unitScale_pos.le (D.height_mem r hr).1
  · have hpos := Nat.pos_of_ne_zero hk
    have hh := positive_find_getD
      (L := List.range' 1 e) (p := fun h => tailHit e b T (h * r)) hpos
    have hkMem : k ∈ List.range' 1 e := hh.1
    have hle : k ≤ 22 := by have hmem := List.mem_range'_1.mp hkMem; omega
    obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp hh.2
    change (k * r + t) % e = b at hmod
    have hcost := repetition_height D hP hu hH hbudget (htail t ht) hb hr hmod
    have hkR : (0 : ℝ) < k := by exact_mod_cast hpos
    rw [budget_div_cast hpos hle]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hkR).mpr (by simpa only [mul_comm] using hcost)) unitScale_pos.le

/-- The integer label width bounds the scaled mass of an occupied label at every cutoff
`s ≤ 7/23`. -/
theorem mass_le_labelWidth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e u b r : ℕ} {E : Finset ℕ} {T A : List ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (ha : (133 / 5720 : ℝ) ≤ a) (hs₀ : 0 ≤ s)
    (hs : s ≤ 7 / 23) (he₄ : 4 ≤ e) (he : e ≤ 19) (hbudget : (2993 / 5720 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hA : ∀ z ∈ A, z ∈ E) (hr : r ∈ E) :
    (unitScale : ℝ) * D.mass r ≤ (labelWidth e b T A r : ℝ) := by
  let f := labelFloor e b T r
  have hf := floor_le_scaled_height D hP hu hH ha he hbudget htail hb hr
  have hpack : (unitScale : ℝ) * D.mass r ≤ ((cutoffUnits - f : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (D.packing r hr) unitScale_pos.le
    have hsub := sub_le_cast_sub cutoffUnits f
    rw [cutoffUnits_cast] at hsub
    change (f : ℝ) ≤ (unitScale : ℝ) * D.height r at hf
    have hsQ := mul_le_mul_of_nonneg_left hs unitScale_pos.le
    linarith only [h, hf, hsub, hsQ]
  have hpure : (unitScale : ℝ) * D.mass r ≤ (pureWidth e b r f : ℝ) := by
    let k := pureMultiplicity e b r
    change (unitScale : ℝ) * D.mass r ≤
      ((if k = 0 then cutoffUnits - f
        else max (cutoffUnits - unitScale / k) (unitScale / k - f) : ℕ) : ℝ)
    by_cases hk : k = 0
    · simpa only [ite_eq_left hk] using hpack
    · rw [ite_eq_right hk, Nat.cast_max]
      have hpos := Nat.pos_of_ne_zero hk
      have hkdata := positive_find_getD
        (L := List.range' 4 (e - 3)) (p := fun h => h * r % e == b) hpos
      have hkMem : k ∈ List.range' 4 (e - 3) := hkdata.1
      have hrange := List.mem_range'_1.mp hkMem
      have hle : k ≤ 22 := by omega
      have hhit : (k : ZMod e) * (r : ZMod e) = (b : ZMod e) := by
        have hmod : (k * r) % e = b := beq_iff_eq.mp hkdata.2
        rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod]
      let q : ℝ := (f : ℝ) / unitScale
      have hq : q ≤ D.height r :=
        (div_le_iff₀ unitScale_pos).mpr (by simpa [mul_comm] using hf)
      have hw := width_le_symmetric D hP hs₀ (by omega : 0 < e) (by omega : 2 ≤ k) hu hb hr hq
        hhit
      have hw' := mul_le_mul_of_nonneg_left hw unitScale_pos.le
      rw [mul_max_of_nonneg _ _ unitScale_pos.le] at hw'
      refine hw'.trans (max_le_max ?_ ?_)
      · have h := sub_le_cast_sub cutoffUnits (unitScale / k)
        rw [cutoffUnits_cast, reciprocal_cast hpos hle] at h
        have hsQ := mul_le_mul_of_nonneg_left hs unitScale_pos.le
        linarith only [h, hsQ]
      · have h := sub_le_cast_sub (unitScale / k) f
        rw [reciprocal_cast hpos hle] at h
        have hqeq : (unitScale : ℝ) * q = f := by
          dsimp [q]; exact mul_div_cancel₀ _ unitScale_pos.ne'
        linarith only [h, hqeq]
  have hbase : (unitScale : ℝ) * D.mass r ≤
      (min (cutoffUnits - f) (pureWidth e b r f) : ℕ) := by
    rw [Nat.cast_min]
    exact le_min hpack hpure
  unfold labelWidth
  by_cases hpair : A.any (fun s => tailHit e b T (r + s))
  · rw [ite_eq_left hpair, Nat.cast_min]
    refine le_min hbase ?_
    obtain ⟨s', hs', h⟩ := List.any_eq_true.mp hpair
    obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp h
    have hcast : (r : ZMod e) + (s' : ZMod e) + (t : ZMod e) = (b : ZMod e) := by
      rw [← Nat.cast_add r s']
      exact cast_sum_hits hmod
    have hres : (∑ i : Fin 2, ((![r, s'] : Fin 2 → ℕ) i : ZMod e)) + (t : ZMod e) =
        (b : ZMod e) := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hcast
    have hword := first_word_ge_of_tail D hP hu hH (htail t ht) hb ![r, s']
      (fun i => by fin_cases i <;> first | exact hr | exact hA s' hs') hres
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hword
    have hm : D.mass r ≤ 2 * (7 / 23 : ℝ) - 2993 / 5720 := by
      linarith only [hword, hbudget, D.packing r hr, (D.height_mem s' (hA s' hs')).2, hs]
    have hp := mul_le_mul_of_nonneg_left hm unitScale_pos.le
    have hpairU : ((pairUnits : ℕ) : ℝ) = 2 * cutoffUnits - budgetUnits := by
      rw [pairUnits, Nat.cast_sub (by decide +kernel), Nat.cast_mul, Nat.cast_ofNat]
    rw [hpairU, cutoffUnits_cast, budgetUnits_cast]
    linarith only [hp]
  · simpa only [ite_eq_right hpair] using hbase

/-- A word of distinct occupied labels meeting the tail pays its widths: the scaled label masses
sum to at most the label widths minus the word's shortfall below `ℓ`. -/
private theorem mass_sum_le_of_loss {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e u b : ℕ} [NeZero e] {E : Finset ℕ} {T A word : List ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (hs : s ≤ 7 / 23)
    (hbudget : (2993 / 5720 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hAnd : A.Nodup) (hAset : A.toFinset = E)
    (hwidth : ∀ r ∈ E, (unitScale : ℝ) * D.mass r ≤ (labelWidth e b T A r : ℝ))
    (hloss : lossValid e b T A word = true) :
    (unitScale : ℝ) * ∑ r ∈ E, D.mass r + budgetUnits ≤
      ((A.map (labelWidth e b T A)).sum : ℝ) +
        ((word.map fun r => cutoffUnits - labelWidth e b T A r).sum : ℝ) := by
  classical
  simp only [lossValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at hloss
  obtain ⟨⟨⟨hnd, hsub⟩, hhit⟩, -⟩ := hloss
  have hWE : word.toFinset ⊆ E := fun r hr => by
    rw [← hAset]; exact List.mem_toFinset.mpr (hsub r (List.mem_toFinset.mp hr))
  obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp hhit
  have hres : (∑ i : Fin word.length, ((word[i.1] : ℕ) : ZMod e)) + (t : ZMod e) =
      (b : ZMod e) := by
    rw [Fin.sum_univ_fun_getElem, ← Nat.cast_list_sum]
    exact cast_sum_hits hmod
  have hword := word_width_le_of_tail D hP hu hH (htail t ht) hb
    (fun i : Fin word.length => word[i.1])
    (fun i => hWE (List.mem_toFinset.mpr (List.getElem_mem _))) hres
  rw [Fin.sum_univ_fun_getElem, ← List.sum_toFinset _ hnd] at hword
  have hcut (r : ℕ) : ((cutoffUnits - labelWidth e b T A r : ℕ) : ℝ) =
      cutoffUnits - labelWidth e b T A r := Nat.cast_sub (labelWidth_le_cutoff _ _ _ _ _)
  have hwordsum : ((word.map fun r => cutoffUnits - labelWidth e b T A r).sum : ℝ) =
      word.length * (cutoffUnits : ℝ) - ∑ r ∈ word.toFinset, (labelWidth e b T A r : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ hnd]
    simp only [Function.comp_apply, hcut]
    rw [Finset.sum_sub_distrib, Finset.sum_const, List.toFinset_card_of_nodup hnd, nsmul_eq_mul]
  have hAsum : ((A.map (labelWidth e b T A)).sum : ℝ) = ∑ r ∈ E, (labelWidth e b T A r : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ hAnd, hAset]
    rfl
  have hsplitW := Finset.sum_sdiff hWE (f := fun r => (labelWidth e b T A r : ℝ))
  have hsplitM := Finset.sum_sdiff hWE (f := D.mass)
  have hrest : (unitScale : ℝ) * ∑ r ∈ E \ word.toFinset, D.mass r ≤
      ∑ r ∈ E \ word.toFinset, (labelWidth e b T A r : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => hwidth r (Finset.sdiff_subset hr)
  have hwordQ := mul_le_mul_of_nonneg_left hword unitScale_pos.le
  have hsQ := mul_le_mul_of_nonneg_left hs unitScale_pos.le
  have hlen : (0 : ℝ) ≤ word.length := Nat.cast_nonneg _
  rw [hwordsum, hAsum, ← hsplitW, ← hsplitM, cutoffUnits_cast, budgetUnits_cast]
  nlinarith only [hrest, hwordQ, hsQ, hlen, hbudget, unitScale_pos]

/-- **Special census leaves.** The realized saturated tail and prefix support of a special
quotient at a cutoff `s ≤ 7/23` give a census leaf. A leaf within the width budget or closed by
a loss word bounds the profile by `3/55`; the remaining leaves are the supports of `hcases`. -/
theorem profile_le_of_special_cases {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H v : ℝ} {e u b : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (he₄ : 4 ≤ e) (he : e ≤ 19) (hE : E ⊆ Finset.Ioo 0 e)
    (hH : 0 ≤ H) (ha : 133 / 5720 ≤ a) (has : a ≤ s) (hs : s ≤ 7 / 23)
    (hbudget : (2993 / 5720 : ℝ) ≤ 1 - H) (hv : 3 / 55 ≤ v)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : (b : ZMod e) ∉ T + T)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) t H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hcases : ∀ (L A : List ℕ), L <+ List.range e → tailValid e b L = true →
      A <+ allowedLabels e b L → (∀ t ∈ L, (t : ZMod e) ∈ T) → A.toFinset = E →
      widthTotal e b L A ≤ e * capUnits ∨ (∃ word, lossValid e b L A word = true) ∨ P s ≤ v) :
    P s ≤ v := by
  classical
  let L : List ℕ := (List.range e).filter fun t : ℕ => decide ((t : ZMod e) ∈ T)
  have hL {t : ℕ} (ht : t ∈ L) : (t : ZMod e) ∈ T := of_decide_eq_true (List.mem_filter.mp ht).2
  have hval (t : ZMod e) (ht : t ∈ T) : t.val ∈ L := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr t.val_lt,
      decide_eq_true (by simpa only [ZMod.natCast_zmod_val] using ht)⟩
  have hL₀ : 0 ∈ L := by simpa only [ZMod.val_zero] using hval 0 hT₀
  have hLnd : L.Nodup := List.nodup_range.filter _
  have hLset : L.toFinset = T.image ZMod.val := by
    ext r
    constructor
    · intro hr
      have hr' := List.mem_toFinset.mp hr
      have hlt := List.mem_range.mp (List.mem_filter.mp hr').1
      exact Finset.mem_image.mpr ⟨(r : ZMod e), hL hr', ZMod.val_natCast_of_lt hlt⟩
    · intro hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      exact List.mem_toFinset.mpr (hval t ht)
  have hLcard : L.length = T.card := by
    rw [← List.toFinset_card_of_nodup hLnd, hLset,
      Finset.card_image_of_injective _ (ZMod.val_injective e)]
  have hLall : L.all (fun r => !tailHit e b L r) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    have hh : tailHit e b L r = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp hh
      exact hmiss (Finset.mem_add.mpr ⟨(r : ZMod e), hL hr, (t : ZMod e), hL ht,
        cast_sum_hits hmod⟩)
    simp [hh]
  have hvalid : tailValid e b L = true := by
    simp [tailValid, hL₀, hLcard, hT, hLall]
  have hAllowed {r : ℕ} (hr : r ∈ E) : r ∈ allowedLabels e b L := by
    have ht := Finset.mem_Ioo.mp (hE hr)
    have hh : tailHit e b L r = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨t, htl, hmod⟩ := tailHit_iff.mp hh
      have hw : (∑ _ : Fin 1, (r : ZMod e)) + (t : ZMod e) = (b : ZMod e) := by
        simpa only [Fin.sum_univ_one] using (cast_sum_hits hmod :
          (r : ZMod e) + (t : ZMod e) = (b : ZMod e))
      have h := first_word_ge_of_tail D hP hu hH (htail _ (hL htl)) hb (fun _ : Fin 1 => r)
        (fun _ => hr) hw
      simp only [Fin.sum_univ_one] at h
      linarith only [h, hbudget, (D.height_mem r hr).2, hs]
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨ht.1, by omega⟩, by simp [hh]⟩
  let A := (allowedLabels e b L).filter fun r => decide (r ∈ E)
  have hA {r : ℕ} : r ∈ A ↔ r ∈ E :=
    List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hAllowed h, decide_eq_true h⟩⟩
  have hAnd : A.Nodup := ((List.nodup_range' (step := 1)).filter _).filter _
  have hAset : A.toFinset = E := Finset.ext fun r => List.mem_toFinset.trans hA
  have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL ht)
  have hwidth (r : ℕ) (hr : r ∈ E) : (unitScale : ℝ) * D.mass r ≤ (labelWidth e b L A r : ℝ) :=
    mass_le_labelWidth D hP hu hH ha ((ha.trans has).trans' (by norm_num)) hs he₄ he hbudget hLf
      hb (fun z hz => hA.mp hz) hr
  have hmass : (unitScale : ℝ) * ∑ r ∈ E, D.mass r ≤ ((A.map (labelWidth e b L A)).sum : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ hAnd, hAset]
    exact Finset.sum_le_sum hwidth
  have hzero : 0 ∉ E := fun h => (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  have hz : (unitScale : ℝ) * D.mass 0 ≤ cutoffUnits - minimumUnits := by
    have hm := D.zero_mass
    rw [min_eq_left has] at hm
    rw [cutoffUnits_cast, minimumUnits_cast]
    have hsQ := mul_le_mul_of_nonneg_left hs unitScale_pos.le
    have haQ := mul_le_mul_of_nonneg_left ha unitScale_pos.le
    have hmQ := mul_le_mul_of_nonneg_left hm unitScale_pos.le
    linarith only [hsQ, haQ, hmQ]
  have htotal : (unitScale : ℝ) * ((e : ℝ) * P s) ≤
      (cutoffUnits : ℝ) - minimumUnits + ((A.map (labelWidth e b L A)).sum : ℝ) := by
    rw [D.total, Finset.sum_insert hzero, mul_add]
    linarith only [hz, hmass]
  have hcapR : (unitScale : ℝ) * ((e : ℝ) * (3 / 55)) = (e : ℝ) * capUnits := by
    rw [capUnits_cast]; ring
  have hmu : (unitScale : ℝ) * ((e : ℝ) * P s) ≤ (unitScale : ℝ) * ((e : ℝ) * (3 / 55)) →
      P s ≤ v := fun h =>
    (le_of_mul_le_mul_left (le_of_mul_le_mul_left h unitScale_pos)
      (by exact_mod_cast NeZero.pos e)).trans hv
  have hmC : minimumUnits ≤ cutoffUnits := by decide +kernel
  rcases hcases L A List.filter_sublist hvalid List.filter_sublist (fun _ => hL) hAset with
    hnum | ⟨word, hloss⟩ | hdirect
  · apply hmu
    have hnum' : ((widthTotal e b L A : ℕ) : ℝ) ≤ ((e * capUnits : ℕ) : ℝ) := by
      exact_mod_cast hnum
    rw [widthTotal, Nat.cast_add, Nat.cast_sub hmC, Nat.cast_mul] at hnum'
    rw [hcapR]
    linarith only [htotal, hnum']
  · apply hmu
    have hloss' := mass_sum_le_of_loss D hP hu hH hs hbudget hLf hb hAnd hAset hwidth hloss
    have hbound := hloss
    simp only [lossValid, Bool.and_eq_true, decide_eq_true_eq] at hbound
    have hnum' := (Nat.cast_le (α := ℝ)).mpr hbound.2
    rw [Nat.cast_add, Nat.cast_add, widthTotal, Nat.cast_add, Nat.cast_sub hmC, Nat.cast_mul]
      at hnum'
    rw [hcapR]
    have hz' := hz
    rw [D.total, Finset.sum_insert hzero, mul_add]
    linarith only [hz', hloss', hnum']
  · exact hdirect

end Erdos361.Row26
