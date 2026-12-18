module

public import Erdos361.UpperBound.Rows.Row21.Basic
public import Erdos361.UpperBound.Rows.Row21.DoubledSmallData
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Anchors.A16.Main
import Erdos361.UpperBound.Rows.Row26.GateReflected
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The fixed-width special cases of the Row 21 doubled comparison -/

@[expose] public section

open Filter Topology
open scoped List Pointwise

namespace Erdos361.Row21

open Shared A15 T6 Certificates.Row21SmallDoubled
open Erdos361.Certificates.Row26Doubled (tailHit tailMultiplicity pureMultiplicity allowedLabels tailValid specialReflected)
open Row26 (tailHit_iff cast_sum_hits zero_reflection)

private theorem unitScale_pos : (0 : ℝ) < unitScale := by norm_num [unitScale]

private theorem unit_cancel (n : ℕ) : (n : ℝ) = unitScale * ((n : ℝ) / unitScale) := by
  field_simp [unitScale_pos.ne']

private theorem positive_find_getD {L : List ℕ} {p : ℕ → Bool}
    (hp : 0 < (L.find? p).getD 0) : (L.find? p).getD 0 ∈ L ∧ p ((L.find? p).getD 0) := by
  cases h : L.find? p with
  | none => simp [h] at hp
  | some k => exact ⟨List.mem_of_find?_eq_some h, (List.find?_eq_some_iff_append.mp h).1⟩

private theorem budget_div_cast {G : Census} {h : ℕ} (hh : 0 < h) (hdiv : h ∣ G.budgetUnits) :
    ((G.budgetUnits / h : ℕ) : ℝ) = unitScale * (((G.budgetUnits : ℝ) / unitScale) / h) := by
  rw [Nat.cast_div hdiv (by exact_mod_cast hh.ne')]
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp [unitScale_pos.ne', hhR]

private theorem reciprocal_cast {h : ℕ} (hh : 0 < h) (hmax : h ≤ 11) :
    ((unitScale / h : ℕ) : ℝ) = unitScale * (1 / h) := by
  have hdvd : h ∣ unitScale := by interval_cases h <;> decide +kernel
  rw [Nat.cast_div hdvd (by exact_mod_cast hh.ne')]
  ring

private theorem cutoffUnits_cast (G : Census) :
    (G.cutoffUnits : ℝ) = unitScale * ((G.cutoffUnits : ℝ) / unitScale) :=
  unit_cancel G.cutoffUnits

private theorem sub_le_cast_sub (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  have h : (x : ℝ) ≤ (y : ℝ) + ((x - y : ℕ) : ℝ) :=
    by exact_mod_cast (show x ≤ y + (x - y) by omega)
  linarith only [h]

/-- Every label width is at most the cutoff. -/
private theorem labelWidth_le_cutoff (G : Census) (e b : ℕ) (T A : List ℕ) (r : ℕ) :
    labelWidth G e b T A r ≤ G.cutoffUnits := by
  unfold labelWidth
  have h : min (G.cutoffUnits - labelFloor G e b T r) (pureWidth G e b r (labelFloor G e b T r)) ≤
      G.cutoffUnits := (min_le_left _ _).trans (Nat.sub_le _ _)
  split_ifs
  · exact (min_le_left _ _).trans h
  · exact h

/-- A repeated occupied label pays the complementary tail budget when it hits the target. -/
private theorem repetition_height {ℓ : ℝ} {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s H : ℝ} {e u b r t k : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s e u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H)
    (hbudget : ℓ ≤ 1 - H)
    (htail : ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hr : r ∈ E) (hh : (k * r + t) % e = b) : ℓ ≤ (k : ℝ) * D.height r := by
  have hres : (∑ _ : Fin k, (r : ZMod e)) + (t : ZMod e) = (b : ZMod e) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul] using (cast_sum_hits hh : ((k * r : ℕ) : ZMod e) + (t : ZMod e) = (b : ZMod e))
  exact hbudget.trans (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      first_word_ge_of_tail D hP hu hH htail hb (fun _ : Fin k => r) (fun _ => hr) hres)

private theorem floor_le_scaled_height {G : Census} {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e u b r : ℕ} {E : Finset ℕ} {T : List ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (ha : (G.minimumUnits : ℝ) / unitScale ≤ a) (he : e ≤ 11)
    (hbudget : (G.budgetUnits : ℝ) / unitScale ≤ 1 - H)
    (hdiv : ∀ h : ℕ, 0 < h → h ≤ 11 → h ∣ G.budgetUnits)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e)) (hr : r ∈ E) :
    (labelFloor G e b T r : ℝ) ≤ (unitScale : ℝ) * D.height r := by
  let k := tailMultiplicity e b T r
  change (max G.minimumUnits (G.budgetUnits / k) : ℕ) ≤ (unitScale : ℝ) * D.height r
  rw [Nat.cast_max, unit_cancel G.minimumUnits]
  have hheight := first_height_ge_minimum D hP hr
  refine max_le (mul_le_mul_of_nonneg_left (ha.trans hheight) unitScale_pos.le) ?_
  by_cases hk : k = 0
  · rw [hk, Nat.div_zero, Nat.cast_zero]
    exact mul_nonneg unitScale_pos.le (D.height_mem r hr).1
  · have hpos := Nat.pos_of_ne_zero hk
    have hh := positive_find_getD
      (L := List.range' 1 e) (p := fun h => tailHit e b T (h * r)) hpos
    have hkMem : k ∈ List.range' 1 e := hh.1
    have hle : k ≤ 11 := by have hmem := List.mem_range'_1.mp hkMem; omega
    obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp hh.2
    change (k * r + t) % e = b at hmod
    have hcost := repetition_height D hP hu hH hbudget (htail t ht) hb hr hmod
    have hkR : (0 : ℝ) < k := by exact_mod_cast hpos
    rw [budget_div_cast hpos (hdiv k hpos hle)]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hkR).mpr (by simpa only [mul_comm] using hcost)) unitScale_pos.le

/-- The integer label width bounds the scaled mass of an occupied label through the census cutoff. -/
private theorem mass_le_labelWidth {G : Census} {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e u b r : ℕ} {E : Finset ℕ} {T A : List ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (ha : (G.minimumUnits : ℝ) / unitScale ≤ a) (hs₀ : 0 ≤ s)
    (hs : s ≤ (G.cutoffUnits : ℝ) / unitScale) (hpairUnits : G.budgetUnits ≤ 2 * G.cutoffUnits)
    (hdiv : ∀ h : ℕ, 0 < h → h ≤ 11 → h ∣ G.budgetUnits) (he₄ : 4 ≤ e) (he : e ≤ 11)
    (hbudget : (G.budgetUnits : ℝ) / unitScale ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hA : ∀ z ∈ A, z ∈ E) (hr : r ∈ E) :
    (unitScale : ℝ) * D.mass r ≤ (labelWidth G e b T A r : ℝ) := by
  let f := labelFloor G e b T r
  have hf := floor_le_scaled_height D hP hu hH ha he hbudget hdiv htail hb hr
  have hpack : (unitScale : ℝ) * D.mass r ≤ ((G.cutoffUnits - f : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (D.packing r hr) unitScale_pos.le
    have hsub := sub_le_cast_sub G.cutoffUnits f
    rw [cutoffUnits_cast G] at hsub
    change (f : ℝ) ≤ (unitScale : ℝ) * D.height r at hf
    have hsQ := mul_le_mul_of_nonneg_left hs unitScale_pos.le
    linarith only [h, hf, hsub, hsQ]
  have hpure : (unitScale : ℝ) * D.mass r ≤ (pureWidth G e b r f : ℝ) := by
    let k := pureMultiplicity e b r
    change (unitScale : ℝ) * D.mass r ≤
      ((if k = 0 then G.cutoffUnits - f
        else max (G.cutoffUnits - unitScale / k) (unitScale / k - f) : ℕ) : ℝ)
    by_cases hk : k = 0
    · simpa only [ite_eq_left hk] using hpack
    · rw [ite_eq_right hk, Nat.cast_max]
      have hpos := Nat.pos_of_ne_zero hk
      have hkdata := positive_find_getD
        (L := List.range' 4 (e - 3)) (p := fun h => h * r % e == b) hpos
      have hkMem : k ∈ List.range' 4 (e - 3) := hkdata.1
      have hrange := List.mem_range'_1.mp hkMem
      have hle : k ≤ 11 := by omega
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
      · have h := sub_le_cast_sub G.cutoffUnits (unitScale / k)
        rw [cutoffUnits_cast G, reciprocal_cast hpos hle] at h
        have hsQ := mul_le_mul_of_nonneg_left hs unitScale_pos.le
        linarith only [h, hsQ]
      · have h := sub_le_cast_sub (unitScale / k) f
        rw [reciprocal_cast hpos hle] at h
        have hqeq : (unitScale : ℝ) * q = f := by
          dsimp [q]; exact mul_div_cancel₀ _ unitScale_pos.ne'
        linarith only [h, hqeq]
  have hbase : (unitScale : ℝ) * D.mass r ≤
      (min (G.cutoffUnits - f) (pureWidth G e b r f) : ℕ) := by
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
    have hm : D.mass r ≤ 2 * ((G.cutoffUnits : ℝ) / unitScale) - (G.budgetUnits : ℝ) / unitScale := by
      linarith only [hword, hbudget, D.packing r hr, (D.height_mem s' (hA s' hs')).2, hs]
    have hp := mul_le_mul_of_nonneg_left hm unitScale_pos.le
    have hpairU : ((pairUnits G : ℕ) : ℝ) = 2 * G.cutoffUnits - G.budgetUnits := by
      rw [pairUnits, Nat.cast_sub hpairUnits, Nat.cast_mul, Nat.cast_ofNat]
    rw [hpairU, cutoffUnits_cast G, unit_cancel G.budgetUnits]
    linarith only [hp]
  · simpa only [ite_eq_right hpair] using hbase

/-- A word of distinct occupied labels meeting the tail pays its widths: the scaled label masses
sum to at most the label widths minus the word's shortfall below `ℓ`. -/
private theorem mass_sum_le_of_loss {G : Census} {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e u b : ℕ} [NeZero e] {E : Finset ℕ} {T A word : List ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (hs : s ≤ (G.cutoffUnits : ℝ) / unitScale)
    (hbudget : (G.budgetUnits : ℝ) / unitScale ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hAnd : A.Nodup) (hAset : A.toFinset = E)
    (hwidth : ∀ r ∈ E, (unitScale : ℝ) * D.mass r ≤ (labelWidth G e b T A r : ℝ))
    (hloss : lossValid G e b T A word = true) :
    (unitScale : ℝ) * ∑ r ∈ E, D.mass r + G.budgetUnits ≤
      ((A.map (labelWidth G e b T A)).sum : ℝ) +
        ((word.map fun r => G.cutoffUnits - labelWidth G e b T A r).sum : ℝ) := by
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
  have hcut (r : ℕ) : ((G.cutoffUnits - labelWidth G e b T A r : ℕ) : ℝ) =
      G.cutoffUnits - labelWidth G e b T A r := Nat.cast_sub (labelWidth_le_cutoff _ _ _ _ _ _)
  have hwordsum : ((word.map fun r => G.cutoffUnits - labelWidth G e b T A r).sum : ℝ) =
      word.length * (G.cutoffUnits : ℝ) - ∑ r ∈ word.toFinset, (labelWidth G e b T A r : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ hnd]
    simp only [Function.comp_apply, hcut]
    rw [Finset.sum_sub_distrib, Finset.sum_const, List.toFinset_card_of_nodup hnd, nsmul_eq_mul]
  have hAsum : ((A.map (labelWidth G e b T A)).sum : ℝ) = ∑ r ∈ E, (labelWidth G e b T A r : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ hAnd, hAset]
    rfl
  have hsplitW := Finset.sum_sdiff hWE (f := fun r => (labelWidth G e b T A r : ℝ))
  have hsplitM := Finset.sum_sdiff hWE (f := D.mass)
  have hrest : (unitScale : ℝ) * ∑ r ∈ E \ word.toFinset, D.mass r ≤
      ∑ r ∈ E \ word.toFinset, (labelWidth G e b T A r : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => hwidth r (Finset.sdiff_subset hr)
  have hwordQ := mul_le_mul_of_nonneg_left hword unitScale_pos.le
  have hsQ := mul_le_mul_of_nonneg_left hs unitScale_pos.le
  have hlen : (0 : ℝ) ≤ word.length := Nat.cast_nonneg _
  rw [hwordsum, hAsum, ← hsplitW, ← hsplitM, cutoffUnits_cast G, unit_cancel G.budgetUnits]
  nlinarith only [hrest, hwordQ, hsQ, hlen, hbudget, unitScale_pos]

/-- **Special census leaves.** The realized saturated tail and prefix support of a special
quotient at a cutoff `s ≤ 7/23` give a census leaf. A leaf within the width budget or closed by
a loss word bounds the profile by the census cap; the remaining leaves are the supports of `hcases`. -/
private theorem profile_le_of_special_cases {G : Census} {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H v : ℝ} {e u b : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (he₄ : 4 ≤ e) (he : e ≤ 11) (hE : E ⊆ Finset.Ioo 0 e)
    (hH : 0 ≤ H) (ha : (G.minimumUnits : ℝ) / unitScale ≤ a) (has : a ≤ s)
    (hs : s ≤ (G.cutoffUnits : ℝ) / unitScale) (hdiv : ∀ h : ℕ, 0 < h → h ≤ 11 → h ∣ G.budgetUnits)
    (hmC : G.minimumUnits ≤ G.cutoffUnits) (hpairUnits : G.budgetUnits ≤ 2 * G.cutoffUnits)
    (hword : (G.cutoffUnits : ℝ) / unitScale < (G.budgetUnits : ℝ) / unitScale)
    (hbudget : (G.budgetUnits : ℝ) / unitScale ≤ 1 - H) (hv : (G.capUnits : ℝ) / unitScale ≤ v)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : (b : ZMod e) ∉ T + T)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) t H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hcases : ∀ (L A : List ℕ), L <+ List.range e → tailValid e b L = true →
      A <+ allowedLabels e b L → (∀ t ∈ L, (t : ZMod e) ∈ T) → A.toFinset = E →
      widthTotal G e b L A ≤ e * G.capUnits ∨ (∃ word, lossValid G e b L A word = true) ∨ P s ≤ v) :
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
      linarith only [h, hbudget, (D.height_mem r hr).2, hs, hword]
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨ht.1, by omega⟩, by simp [hh]⟩
  let A := (allowedLabels e b L).filter fun r => decide (r ∈ E)
  have hA {r : ℕ} : r ∈ A ↔ r ∈ E :=
    List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hAllowed h, decide_eq_true h⟩⟩
  have hAnd : A.Nodup := ((List.nodup_range' (step := 1)).filter _).filter _
  have hAset : A.toFinset = E := Finset.ext fun r => List.mem_toFinset.trans hA
  have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL ht)
  have hwidth (r : ℕ) (hr : r ∈ E) : (unitScale : ℝ) * D.mass r ≤ (labelWidth G e b L A r : ℝ) :=
    mass_le_labelWidth D hP hu hH ha ((ha.trans has).trans' (by positivity)) hs hpairUnits hdiv
      he₄ he hbudget hLf
      hb (fun z hz => hA.mp hz) hr
  have hmass : (unitScale : ℝ) * ∑ r ∈ E, D.mass r ≤ ((A.map (labelWidth G e b L A)).sum : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ hAnd, hAset]
    exact Finset.sum_le_sum hwidth
  have hzero : 0 ∉ E := fun h => (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  have hz : (unitScale : ℝ) * D.mass 0 ≤ G.cutoffUnits - G.minimumUnits := by
    have hm := D.zero_mass
    rw [min_eq_left has] at hm
    rw [cutoffUnits_cast G, unit_cancel G.minimumUnits]
    have hsQ := mul_le_mul_of_nonneg_left hs unitScale_pos.le
    have haQ := mul_le_mul_of_nonneg_left ha unitScale_pos.le
    have hmQ := mul_le_mul_of_nonneg_left hm unitScale_pos.le
    linarith only [hsQ, haQ, hmQ]
  have htotal : (unitScale : ℝ) * ((e : ℝ) * P s) ≤
      (G.cutoffUnits : ℝ) - G.minimumUnits + ((A.map (labelWidth G e b L A)).sum : ℝ) := by
    rw [D.total, Finset.sum_insert hzero, mul_add]
    linarith only [hz, hmass]
  have hcapR : (unitScale : ℝ) * ((e : ℝ) * ((G.capUnits : ℝ) / unitScale)) = (e : ℝ) * G.capUnits := by
    calc
      _ = (e : ℝ) * (unitScale * ((G.capUnits : ℝ) / unitScale)) := by ring
      _ = _ := by rw [← unit_cancel G.capUnits]
  have hmu : (unitScale : ℝ) * ((e : ℝ) * P s) ≤ (unitScale : ℝ) * ((e : ℝ) * ((G.capUnits : ℝ) / unitScale)) →
      P s ≤ v := fun h =>
    (le_of_mul_le_mul_left (le_of_mul_le_mul_left h unitScale_pos)
      (by exact_mod_cast NeZero.pos e)).trans hv
  rcases hcases L A List.filter_sublist hvalid List.filter_sublist (fun _ => hL) hAset with
    hnum | ⟨word, hloss⟩ | hdirect
  · apply hmu
    have hnum' : ((widthTotal G e b L A : ℕ) : ℝ) ≤ ((e * G.capUnits : ℕ) : ℝ) := by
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

/-- At order nine the larger donor pays for both donor widths. -/
private theorem nine_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s H : ℝ} {u b x y z tx ty tz : ℕ} {E : Finset ℕ} {T : List ℕ}
    (D : DenseMassData U S P a s 9 u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod 9)) (hH : 0 ≤ H) (ha : 11 / 500 ≤ a) (hs₁ : 3 / 10 ≤ s)
    (hs₂ : s ≤ 7 / 23) (hbudget : (261 / 500 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod 9) (t : ZMod 9) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 9) * (n : ZMod 9) = (b : ZMod 9))
    (hsum : ((9 : ℕ) : ℝ) * P s = D.mass 0 + D.mass x + D.mass y + D.mass z)
    (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E)
    (hx₃ : ((3 : ℕ) : ZMod 9) * (x : ZMod 9) = (b : ZMod 9))
    (hy₃ : ((3 : ℕ) : ZMod 9) * (y : ZMod 9) = (b : ZMod 9))
    (htx : tx ∈ T) (hhx : (2 * x + tx) % 9 = b) (hty : ty ∈ T) (hhy : (2 * y + ty) % 9 = b)
    (htz : tz ∈ T) (hhz : (4 * z + tz) % 9 = b) : P s ≤ 3 / 55 := by
  push_cast at hsum
  have hcx := repetition_height D hP hu hH hbudget (htail tx htx) hb hx hhx
  have hcy := repetition_height D hP hu hH hbudget (htail ty hty) hb hy hhy
  have hcz := repetition_height D hP hu hH hbudget (htail tz htz) hb hz hhz
  push_cast at hcx hcy hcz
  have hs₀ : (0 : ℝ) ≤ s := by linarith only [hs₁, hs₂]
  have hlam : (11 / 500 : ℝ) ≤ min a (min (1 - ((3 : ℕ) : ℝ) * s) s) := by
    push_cast
    exact le_min ha (le_min (by linarith only [hs₂]) (by linarith only [hs₁]))
  have hreflect {w : ℕ} (hw : w ∈ E) (hw₃ : ((3 : ℕ) : ZMod 9) * (w : ZMod 9) = (b : ZMod 9))
      (hcw : (261 / 500 : ℝ) ≤ 2 * D.height w) :
      D.mass 0 + 3 * D.mass w ≤ s - 11 / 500 := by
    have h := zero_reflection D D hP hu hb hw (k := 3) (by norm_num) hw₃ hs₀ le_rfl
      (by linarith only [hs₂]) (by push_cast; linarith only [hs₂])
    have htrim : max 0 ((1 - s) / ((3 : ℕ) : ℝ) - D.height w) ≤ 0 :=
      max_le le_rfl (by push_cast; linarith only [hs₁, hcw])
    push_cast at h htrim
    linarith only [h, htrim, hlam]
  have hrx := hreflect hx hx₃ hcx
  have hry := hreflect hy hy₃ hcy
  have hpz := D.packing z hz
  have hmx := D.mass_nonneg x
  have hmy := D.mass_nonneg y
  rcases le_total (D.mass x) (D.mass y) with h | h
  · linarith only [hsum, hry, h, hmx, hmy, hpz, hcz, hs₁, hs₂]
  · linarith only [hsum, hrx, h, hmx, hmy, hpz, hcz, hs₁, hs₂]

private theorem nine_reflected {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s H : ℝ} {u b : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s 9 u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod 9)) (hH : 0 ≤ H)
    (ha : 11 / 500 ≤ a) (hs₁ : 3 / 10 ≤ s) (hs₂ : s ≤ 7 / 23) (hbudget : 261 / 500 ≤ 1 - H)
    (L A : List ℕ) (hmem : (9, b, L, A) ∈ specialReflected)
    (htail : ∀ t ∈ L, ProfileTail U S (u : ZMod 9) (t : ZMod 9) H) (hAE : A.toFinset = E)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 9) * (n : ZMod 9) = b) : P s ≤ 3 / 55 := by
  simp only [specialReflected, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ |
    ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  all_goals first
    | exact absurd h (by norm_num)
    | subst hAE
  · exact nine_bound (x := 1) (y := 4) (z := 5) (tx := 1) (ty := 4) (tz := 1) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nine_bound (x := 1) (y := 7) (z := 8) (tx := 1) (ty := 7) (tz := 7) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nine_bound (x := 4) (y := 7) (z := 2) (tx := 4) (ty := 7) (tz := 4) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nine_bound (x := 2) (y := 8) (z := 1) (tx := 2) (ty := 8) (tz := 2) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nine_bound (x := 2) (y := 5) (z := 7) (tx := 2) (ty := 5) (tz := 5) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact nine_bound (x := 5) (y := 8) (z := 4) (tx := 5) (ty := 8) (tz := 8) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Order nine at the low-scale floor.** The profile at `7/23` is at most `3/55`
whenever a saturated doubled tail starts by `1/2 - a`. -/
theorem lowDoubledNine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n)
    (ha : 11 / 500 ≤ a) (ha₁ : a ≤ 327 / 5000) (T : Finset (ZMod 9)) (b : ZMod 9)
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = 9) (hmiss : b ∉ T + T)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod 9) r (1 / 2 - a)) : P (7 / 23) ≤ 3 / 55 := by
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
  obtain ⟨n, hcn, hbn⟩ := (hclass.and hb).exists
  have hn₃ := Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 420).trans hcn)
  have hres := congrArg ZMod.val hbn
  rw [ZMod.val_natCast] at hres
  have hbmod : b.val % 3 = 0 := by rw [← hres, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), hn₃]
  have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb₀ ((ZMod.val_eq_zero b).mp h)
  have hblt := b.val_lt
  have hcheck : check b.val = true := by
    rcases (show b.val = 3 ∨ b.val = 6 by omega) with hbval | hbval
    · rw [hbval]; exact check_three
    · rw [hbval]; exact check_six
  have hu : IsUnit ((1 : ℕ) : ZMod 9) := by simp
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 7 / 23) (by decide : 0 < 9) hu
  have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod 9) * (n : ZMod 9) = (b.val : ZMod 9) := by
    simpa only [Nat.cast_one, one_mul, ZMod.natCast_zmod_val] using hb
  refine profile_le_of_special_cases (G := nine) (H := 1 / 2 - a) D hP hu (by decide) (by decide) hE
    (by linarith) (by norm_num [nine, unitScale] at ha ⊢; linarith) (by linarith)
    (by norm_num [nine, unitScale])
    (fun h hh hhi => by interval_cases h <;> decide +kernel) (by decide) (by decide)
    (by norm_num [nine, unitScale]) (by norm_num [nine, unitScale]; linarith)
    (by norm_num [nine, unitScale]) T hT₀ hT ?_ ?_ hb' ?_
  · simpa only [ZMod.natCast_zmod_val] using hmiss
  · simpa only [Nat.cast_one] using htail
  intro L A hL hvalid hA hLT hAE
  rcases nine_cases hcheck hL hvalid hA with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (nine_reflected (H := 1 / 2 - a) D hP hu (by linarith) ha (by norm_num) le_rfl
      (by linarith) L A h (fun t ht => by simpa only [Nat.cast_one] using htail _ (hLT t ht)) hAE hb'))

/-- A layer of the prefix is bounded by the number of occupied quotient labels. -/
private theorem layer_le_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a l m : ℝ} {e u : ℕ} {A : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hl0 : 0 ≤ l) (hlm : l ≤ m)
    (hrealize : ∀ᶠ n : ℕ in U, denseLabels (S n) ⌊m * n⌋₊ e u = A) :
    (P m - P l) * e ≤ A.card * (m - l) := by
  classical
  have hm0 : 0 ≤ m := hl0.trans hlm
  have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ), (e : ℝ) * ((semigroupPrefixCard (S n) ⌊m * n⌋₊ : ℝ) -
      semigroupPrefixCard (S n) ⌊l * n⌋₊) ≤ A.card * (((⌊m * n⌋₊ : ℝ) - ⌊l * n⌋₊) + e) := by
    filter_upwards [hrealize] with n hn
    have hle : ⌊l * n⌋₊ ≤ ⌊m * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlm (Nat.cast_nonneg n))
    rw [semigroupPrefixCard_eq_add (S n) hle, Nat.cast_add, add_sub_cancel_left]
    -- The members of the layer have labels in `A`.
    have hmaps : ∀ z ∈ (Finset.Ioc ⌊l * n⌋₊ ⌊m * n⌋₊).filter (· ∈ S n),
        (u : ZMod e) * (z : ZMod e) ∈ A := by
      intro z hz
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      have hzT := (Finset.mem_Ioc.mp hzI).2
      rw [← hn]
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le z, hzT⟩, hzS⟩, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, Finset.mul_sum]
    -- Each label has at most `(E_m - E_l)/e + 1` members in the layer.
    have hlabel (r : ZMod e) : (e : ℝ) * (((Finset.Ioc ⌊l * n⌋₊ ⌊m * n⌋₊).filter (· ∈ S n)).filter
        fun z : ℕ => (u : ZMod e) * (z : ZMod e) = r).card ≤ ((⌊m * n⌋₊ : ℝ) - ⌊l * n⌋₊) + e := by
      have h := mul_card_le_of_modEq (A := (⌊l * n⌋₊ : ℤ) + 1) (B := ⌊m * n⌋₊)
        (F := ((Finset.Ioc ⌊l * n⌋₊ ⌊m * n⌋₊).filter (· ∈ S n)).filter
          fun z : ℕ => (u : ZMod e) * (z : ZMod e) = r) (e := e) (fun z hz => by
          obtain ⟨hz, -⟩ := Finset.mem_filter.mp hz
          have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1
          constructor <;> omega)
        fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
          (hu.mul_left_cancel ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm))
      have h' : (((e : ℤ) * (((Finset.Ioc ⌊l * n⌋₊ ⌊m * n⌋₊).filter (· ∈ S n)).filter
          fun z : ℕ => (u : ZMod e) * (z : ZMod e) = r).card : ℤ) : ℝ) ≤
          ((max 0 ((⌊m * n⌋₊ : ℤ) - (⌊l * n⌋₊ + 1) + e) : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      have hle' : ((⌊l * n⌋₊ : ℕ) : ℝ) ≤ ⌊m * n⌋₊ := by exact_mod_cast hle
      refine h'.trans (max_le (by linarith) (by linarith))
    calc ∑ r ∈ A, (e : ℝ) * (((Finset.Ioc ⌊l * n⌋₊ ⌊m * n⌋₊).filter (· ∈ S n)).filter
          fun z : ℕ => (u : ZMod e) * (z : ZMod e) = r).card
        ≤ ∑ _r ∈ A, (((⌊m * n⌋₊ : ℝ) - ⌊l * n⌋₊) + e) := Finset.sum_le_sum fun r _ => hlabel r
      _ = A.card * (((⌊m * n⌋₊ : ℝ) - ⌊l * n⌋₊) + e) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hfloor (y : ℝ) (hy : 0 ≤ y) : Tendsto (fun n : ℕ => (⌊y * n⌋₊ : ℝ) / n) U (𝓝 y) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hy))
  have hPm : Tendsto (fun n => (semigroupPrefixCard (S n) ⌊m * n⌋₊ : ℝ) / n) U (𝓝 (P m)) :=
    hP.tendsto m
  have hPl : Tendsto (fun n => (semigroupPrefixCard (S n) ⌊l * n⌋₊ : ℝ) / n) U (𝓝 (P l)) :=
    hP.tendsto l
  have hconst : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  have hlim := le_of_eventually_le_div (tendsto_mul_div (e : ℝ) (tendsto_sub_div hPm hPl))
    (tendsto_mul_div (A.card : ℝ)
      (tendsto_add_div (tendsto_sub_div (hfloor m hm0) (hfloor l hl0)) hconst)) hbound
  linarith

private theorem upperDoubledEleven_of_census {G : Census} (hcheck : elevenCheck G = true)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (ha : 27 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000) (hs₀ : 1863 / 6160 ≤ s)
    (has : a ≤ s) (hs₁ : s ≤ (G.cutoffUnits : ℝ) / unitScale)
    (hmin : (G.minimumUnits : ℝ) / unitScale ≤ a) (hdiv : ∀ h : ℕ, 0 < h → h ≤ 11 → h ∣ G.budgetUnits)
    (hmC : G.minimumUnits ≤ G.cutoffUnits) (hpair : G.budgetUnits ≤ 2 * G.cutoffUnits)
    (hword : (G.cutoffUnits : ℝ) / unitScale < (G.budgetUnits : ℝ) / unitScale)
    (hbudget : (G.budgetUnits : ℝ) / unitScale ≤ 1 - (1 / 2 - a))
    (hv : (G.capUnits : ℝ) / unitScale ≤ bound s)
    (T : Finset (ZMod 11)) (b : ZMod 11) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = 11)
    (hmiss : b ∉ T + T) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod 11) r (1 / 2 - a)) : P s ≤ bound s := by
  classical
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
  have hbu : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
  let u := (b⁻¹).val
  have huval : (u : ZMod 11) = b⁻¹ := ZMod.natCast_zmod_val _
  have hu : IsUnit (u : ZMod 11) := by rw [huval]; exact hbu.inv
  have hub : (u : ZMod 11) * b = 1 := by rw [huval, ZMod.inv_mul_of_unit _ hbu]
  let T' := T.image (fun r => (u : ZMod 11) * r)
  have hT'₀ : 0 ∈ T' := Finset.mem_image.mpr ⟨0, hT₀, mul_zero _⟩
  have hT' : 2 * T'.card + 1 = 11 := by
    rw [show T'.card = T.card from Finset.card_image_of_injective _ (fun _ _ h => hu.mul_left_cancel h), hT]
  have hmiss' : ((1 : ℕ) : ZMod 11) ∉ T' + T' := by
    intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hy
    exact hmiss (Finset.mem_add.mpr ⟨r, hr, r', hr', hu.mul_left_cancel (by rw [mul_add, hxy, hub, Nat.cast_one])⟩)
  have htail' (r : ZMod 11) (hr : r ∈ T') : ProfileTail U S (u : ZMod 11) r (1 / 2 - a) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    intro ε hε
    filter_upwards [htail t ht ε hε] with n hn y hy hyH
    exact hn y (by simpa only [one_mul] using hu.mul_left_cancel hy) hyH
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = ((1 : ℕ) : ZMod 11) :=
    hb.mono fun _ hn => by rw [hn, hub, Nat.cast_one]
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U (fun n => denseLabels (S n) ⌊s * n⌋₊ 11 u)
  have hQ₀ : (0 : ZMod 11) ∈ Q := by
    obtain ⟨n, hn⟩ := hQ.exists
    rw [← hn, denseLabels]
    exact Finset.mem_image.mpr ⟨0, by simp, by simp⟩
  let E := (Q.image ZMod.val).erase 0
  have hE : E ⊆ Finset.Ioo 0 11 := by
    intro r hr
    obtain ⟨hr₀, hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hr₀, v.val_lt⟩
  have heq : insert 0 E = Q.image ZMod.val :=
    Finset.insert_erase (Finset.mem_image.mpr ⟨0, hQ₀, ZMod.val_zero⟩)
  have hrealize : ∀ᶠ n : ℕ in U, denseLabels (S n) ⌊s * n⌋₊ 11 u =
      (insert 0 E).image (Nat.cast : ℕ → ZMod 11) := by
    rw [heq, Finset.image_image]
    filter_upwards [hQ] with n hn
    rw [hn]
    simp only [Function.comp_def, ZMod.natCast_zmod_val, Finset.image_id']
  obtain ⟨D⟩ := denseMassData_of_labels hP (by linarith) (by decide) hu hE hrealize
  refine profile_le_of_special_cases (G := G) (H := 1 / 2 - a) (v := bound s) D hP hu
    (by decide) (by decide) hE (by linarith) hmin has hs₁ hdiv hmC hpair hword hbudget hv
    T' hT'₀ hT' hmiss' htail' hb' ?_
  intro L A hL hvalid hA hLT hAE
  rcases eleven_cases hcheck hL hvalid hA with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ?_)
  have hcard : Q.card ≤ 4 := by
    have hcardE : E.card ≤ 3 := by
      rw [← hAE]
      exact (List.toFinset_card_le A).trans h
    have hzero : 0 ∉ E := Finset.notMem_erase _ _
    have h := congrArg Finset.card heq
    rw [Finset.card_insert_of_notMem hzero, Finset.card_image_of_injective _ (ZMod.val_injective 11)] at h
    omega
  have hpos : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) := by
    filter_upwards [hP.scale.eventually (lt_mem_nhds (show (0 : ℝ) < a by linarith))] with n hn
    exact Nat.pos_of_ne_zero fun hz => (by simp [hz] at hn)
  have hanchor := A16.scaledPrefixBound.profile_le hP (hD.and hpos) (by linarith) (by linarith)
  have h₀ : (3 / 10 : ℝ) ≤ s := by linarith
  have h := layer_le_support hP hu (by norm_num : (0 : ℝ) ≤ 3 / 10) h₀ hQ
  have hQcardR : (Q.card : ℝ) ≤ 4 := by exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hQcardR (sub_nonneg.mpr h₀)
  unfold bound
  norm_num at h
  linarith only [hanchor, h, hmul]

/-- At most four occupied labels give the row slope after clipping at `3/10`.
The other order-eleven supports use the fixed width sum or one word repair. -/
theorem upperDoubledEleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (ha : 27 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000) (hs₀ : 1863 / 6160 ≤ s) (hs₁ : s ≤ 7 / 23)
    (T : Finset (ZMod 11)) (b : ZMod 11) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = 11)
    (hmiss : b ∉ T + T) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod 11) r (1 / 2 - a)) : P s ≤ bound s :=
  upperDoubledEleven_of_census eleven_checked hP hD ha ha₁ hs₀ (by linarith)
    (by norm_num [eleven, unitScale]; linarith) (by norm_num [eleven, unitScale]; linarith)
    (fun h hh hhi => by interval_cases h <;> decide +kernel) (by decide) (by decide)
    (by norm_num [eleven, unitScale]) (by norm_num [eleven, unitScale]; linarith)
    (by norm_num [eleven, unitScale, bound]; linarith) T b hT₀ hT hmiss hb htail

/-- The order-eleven comparison for right cutoffs uses the census through `43/140`. -/
theorem rightDoubledEleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (ha : 159 / 5750 ≤ a) (ha₁ : a ≤ 327 / 5000) (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (T : Finset (ZMod 11)) (b : ZMod 11) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = 11)
    (hmiss : b ∉ T + T) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod 11) r (1 / 2 - a)) : P s ≤ bound s :=
  upperDoubledEleven_of_census elevenRight_checked hP hD (by linarith) ha₁ (by linarith)
    (by linarith) (by norm_num [elevenRight, unitScale]; linarith)
    (by norm_num [elevenRight, unitScale]; linarith)
    (fun h hh hhi => by interval_cases h <;> decide +kernel) (by decide) (by decide)
    (by norm_num [elevenRight, unitScale]) (by norm_num [elevenRight, unitScale]; linarith)
    (by norm_num [elevenRight, unitScale, bound]; linarith) T b hT₀ hT hmiss hb htail

end Erdos361.Row21
