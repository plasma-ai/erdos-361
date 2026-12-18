module

public import Erdos361.UpperBound.Rows.Row26.G27Doubled

import Erdos361.UpperBound.Rows.Row26.GateSpecial
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The exceptional doubled quotients of the right range

At the cutoff `11/36` the contracted doubled tails cap the widths in orders 9, 13 and 17.
Repetition into a tail bounds each label's first height, a pure hit gives a symmetric
width bound, and a pair meeting a tail bounds the combined width of its two labels.
The width census leaves one support at order 13. Its pair of distinct labels `9, 10`
meets the tail at `8`, so their combined width is charged once. -/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.G27

open Shared T6 A15 Row26 Certificates.Row26Doubled

private def specialFloor (e b : ℕ) (L : List ℕ) (r : ℕ) : ℚ :=
  max (1 / 25) ((27 / 50) / (tailMultiplicity e b L r : ℚ))

private def specialSingleWidth (e b : ℕ) (L : List ℕ) (r : ℕ) : ℚ :=
  let f := specialFloor e b L r
  let k := pureMultiplicity e b r
  let packing := 11 / 36 - f
  if k = 0 then packing else min packing (max (11 / 36 - 1 / k) (1 / k - f))

private def specialWidth (e b : ℕ) (L A : List ℕ) (r : ℕ) : ℚ :=
  let width := specialSingleWidth e b L r
  if A.any (fun t => tailHit e b L (r + t)) then min width (2 * (11 / 36) - 27 / 50) else width

private def specialLeafOK (e b : ℕ) (L A : List ℕ) : Bool :=
  decide (11 / 36 - 1 / 25 + (A.map (specialWidth e b L A)).sum ≤ (e : ℚ) * (33 / 598)) ||
    decide (e = 13 ∧ b = 1 ∧ L = [0, 8, 9, 10, 11, 12] ∧ A = [9, 10, 11, 12])

private def specialTailOK (e b : ℕ) (L : List ℕ) : Bool :=
  (allowedLabels e b L).sublists.all (specialLeafOK e b L)

private def specialTails (e b : ℕ) : List (List ℕ) :=
  (((List.range' 1 (e - 1)).sublistsLen ((e - 3) / 2)).map (0 :: ·)).filter (tailValid e b)

private theorem nineThree_ok : (specialTails 9 3).all (specialTailOK 9 3) = true := by decide +kernel

private theorem nineSix_ok : (specialTails 9 6).all (specialTailOK 9 6) = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
private theorem thirteenOne_ok : (specialTails 13 1).all (specialTailOK 13 1) = true := by
  decide +kernel

private def seventeenBatch (offset : ℕ) : Bool :=
  (((specialTails 17 1).drop offset).take 32).all (specialTailOK 17 1)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
private theorem seventeenOne₀ : seventeenBatch 0 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
private theorem seventeenOne₁ : seventeenBatch 32 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
private theorem seventeenOne₂ : seventeenBatch 64 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
private theorem seventeenOne₃ : seventeenBatch 96 = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
private theorem seventeenOne_end : ((specialTails 17 1).drop 128).all (specialTailOK 17 1) = true := by
  decide +kernel

private theorem seventeenOne_suffix {offset : ℕ} (hbatch : seventeenBatch offset = true)
    (hsuffix : ((specialTails 17 1).drop (offset + 32)).all (specialTailOK 17 1) = true) :
    ((specialTails 17 1).drop offset).all (specialTailOK 17 1) = true := by
  rw [← List.take_append_drop 32 ((specialTails 17 1).drop offset), List.all_append, List.drop_drop,
    Bool.and_eq_true]
  exact ⟨hbatch, hsuffix⟩

private theorem seventeenOne_ok : (specialTails 17 1).all (specialTailOK 17 1) = true := by
  simpa only [List.drop_zero] using seventeenOne_suffix seventeenOne₀
    (seventeenOne_suffix seventeenOne₁
      (seventeenOne_suffix seventeenOne₂ (seventeenOne_suffix seventeenOne₃ seventeenOne_end)))

private theorem specialLeaf_sound {e b : ℕ} {L A : List ℕ}
    (hcheck : (specialTails e b).all (specialTailOK e b) = true)
    (hL : L <+ List.range e) (hvalid : tailValid e b L = true)
    (hA : A <+ allowedLabels e b L) : specialLeafOK e b L A = true := by
  have hv := hvalid
  simp only [tailValid, Bool.and_eq_true, beq_iff_eq] at hv
  have hzero : 0 ∈ L := List.contains_iff_mem.mp hv.1.1
  have hrange : List.range e = 0 :: List.range' 1 (e - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    simp only [List.range_eq_range', List.range'_succ, Nat.zero_add, Nat.succ_sub_one]
  have hmem : L ∈ specialTails e b := by
    apply List.mem_filter.mpr
    refine ⟨?_, hvalid⟩
    rw [hrange] at hL
    rcases List.sublist_cons_iff.mp hL with hskip | ⟨rest, rfl, hsub⟩
    · have := (List.mem_range'_1.mp (hskip.subset hzero)).1
      omega
    · have hlen : rest.length = (e - 3) / 2 := by
        have hcard := hv.1.2
        simp only [List.length_cons] at hcard
        omega
      exact List.mem_map.mpr ⟨rest, List.mem_sublistsLen.mpr ⟨hsub, hlen⟩, rfl⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp hcheck L hmem) A (List.mem_sublists.mpr hA)

private theorem find_positive {p : ℕ → Bool} {L : List ℕ} (h : 0 < (L.find? p).getD 0) :
    (L.find? p).getD 0 ∈ L ∧ p ((L.find? p).getD 0) = true := by
  cases hf : L.find? p with
  | none => simp [hf] at h
  | some k =>
    exact ⟨List.mem_of_find?_eq_some hf, (List.find?_eq_some_iff_append.mp hf).1⟩

private theorem pair_mass_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {e u b r v t : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a (11 / 36) e u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod e)) (ha : 1 / 25 ≤ a)
    (hH : 0 ≤ 1 / 2 - a) (hr : r ∈ E) (hv : v ∈ E)
    (ht : ProfileTail U S (u : ZMod e) (t : ZMod e) (1 / 2 - a))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hmod : (r + v + t) % e = b) : D.mass r + D.mass v ≤ 2 * (11 / 36) - 27 / 50 := by
  have hcast : (r : ZMod e) + (v : ZMod e) + (t : ZMod e) = (b : ZMod e) := by
    rw [← Nat.cast_add r v]
    exact cast_sum_hits hmod
  have hres : (∑ i : Fin 2, ((![r, v] : Fin 2 → ℕ) i : ZMod e)) + (t : ZMod e) =
      (b : ZMod e) := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hcast
  have hword := word_width_le_of_tail D hP hu hH ht hb ![r, v]
    (fun i => by fin_cases i <;> first | exact hr | exact hv) hres
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hword
  linarith

private theorem special_width_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {e u b r : ℕ} {E : Finset ℕ} {L A : List ℕ}
    (D : DenseMassData U S P a (11 / 36) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (he : 0 < e) (ha : 1 / 25 ≤ a) (hH : 0 ≤ 1 / 2 - a)
    (htail : ∀ t ∈ L, ProfileTail U S (u : ZMod e) (t : ZMod e) (1 / 2 - a))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hA : ∀ v ∈ A, v ∈ E) (hr : r ∈ E) : D.mass r ≤ (specialWidth e b L A r : ℝ) := by
  let m := tailMultiplicity e b L r
  have hf : ((specialFloor e b L r : ℚ) : ℝ) ≤ D.height r := by
    have hheight := first_height_ge_minimum D hP hr
    simp only [specialFloor, Rat.cast_max, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_one]
    refine max_le (ha.trans hheight) ?_
    change (27 / 50 : ℝ) / m ≤ D.height r
    by_cases hm : m = 0
    · simpa only [hm, Nat.cast_zero, div_zero] using (D.height_mem r hr).1
    · have hm₀ := Nat.pos_of_ne_zero hm
      have h := find_positive
        (L := List.range' 1 e) (p := fun h => tailHit e b L (h * r)) hm₀
      obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp h.2
      change (m * r + t) % e = b at hmod
      have hcast : ((m * r : ℕ) : ZMod e) + (t : ZMod e) = (b : ZMod e) := cast_sum_hits hmod
      have hres : (∑ _ : Fin m, (r : ZMod e)) + (t : ZMod e) = (b : ZMod e) := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul] using hcast
      have hcost := first_word_ge_of_tail D hP hu hH (htail t ht) hb
        (fun _ : Fin m => r) (fun _ => hr) hres
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcost
      exact (div_le_iff₀ (by exact_mod_cast hm₀)).mpr (by linarith)
  have hpack : D.mass r ≤ (11 / 36 : ℝ) - (specialFloor e b L r : ℝ) :=
    (D.packing r hr).trans (sub_le_sub_left hf _)
  have hsingle : D.mass r ≤ (specialSingleWidth e b L r : ℝ) := by
    let k := pureMultiplicity e b r
    unfold specialSingleWidth
    dsimp only
    change D.mass r ≤ ((if k = 0 then _ else _ : ℚ) : ℝ)
    by_cases hk : k = 0
    · rw [ite_eq_left hk]
      simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using hpack
    · have hk₀ := Nat.pos_of_ne_zero hk
      have h := find_positive (L := List.range' 4 (e - 3)) (p := fun h => h * r % e == b) hk₀
      have hk₄ : 4 ≤ k := (List.mem_range'_1.mp h.1).1
      have hk₂ : 2 ≤ k := (by decide : 2 ≤ 4).trans hk₄
      have hmod : (k * r) % e = b := beq_iff_eq.mp h.2
      have hhit : (k : ZMod e) * (r : ZMod e) = (b : ZMod e) := by
        rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod]
      have hpure := width_le_symmetric D hP (by norm_num) he hk₂ hu hb hr hf hhit
      rw [ite_eq_right hk]
      simpa only [Rat.cast_sub, Rat.cast_min, Rat.cast_max, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_ofNat, Rat.cast_one] using le_min hpack hpure
  unfold specialWidth
  dsimp only
  by_cases hpair : A.any (fun v => tailHit e b L (r + v)) = true
  · rw [ite_eq_left hpair, Rat.cast_min]
    refine le_min hsingle ?_
    obtain ⟨v, hv, hhit⟩ := List.any_eq_true.mp hpair
    obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp hhit
    have h := pair_mass_le D hP hu ha hH hr (hA v hv) (htail t ht) hb hmod
    norm_num
    linarith [D.mass_nonneg v]
  · rwa [ite_eq_right hpair]

private theorem special_normalized {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {e u b : ℕ} [NeZero e] (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (ha : 1 / 25 ≤ a)
    {T : Finset (ZMod e)} (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : (b : ZMod e) ∉ T + T)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) t (1 / 2 - a))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hcheck : (specialTails e b).all (specialTailOK e b) = true) : P (11 / 36) ≤ 33 / 598 := by
  by_cases has : a ≤ 11 / 36
  swap
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge has)]
    norm_num
  classical
  have he : 0 < e := NeZero.pos e
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 11 / 36) he hu
  have hH : 0 ≤ 1 / 2 - a := by linarith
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
      linarith [(D.height_mem r hr).2]
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨ht.1, by omega⟩, by simp [hh]⟩
  let A := (allowedLabels e b L).filter fun r => decide (r ∈ E)
  have hA {r : ℕ} : r ∈ A ↔ r ∈ E :=
    List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hAllowed h, decide_eq_true h⟩⟩
  have hAnd : A.Nodup := ((List.nodup_range' (step := 1)).filter _).filter _
  have hAset : A.toFinset = E := Finset.ext fun r => List.mem_toFinset.trans hA
  have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL ht)
  have hwidth (r : ℕ) (hr : r ∈ E) : D.mass r ≤ (specialWidth e b L A r : ℝ) :=
    special_width_le D hP hu he ha hH hLf hb (fun _ hv => hA.mp hv) hr
  have hzero : 0 ∉ E := fun h => (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  have hz : D.mass 0 ≤ 11 / 36 - 1 / 25 := by
    have h := D.zero_mass
    rw [min_eq_left has] at h
    linarith
  have hleaf := specialLeaf_sound (L := L) (A := A) hcheck List.filter_sublist hvalid
    List.filter_sublist
  simp only [specialLeafOK, Bool.or_eq_true, decide_eq_true_eq] at hleaf
  refine le_of_mul_le_mul_left ?_ (by exact_mod_cast he : (0 : ℝ) < e)
  rw [D.total, Finset.sum_insert hzero]
  rcases hleaf with hnum | ⟨he', hb', hLid, hAid⟩
  · have hmass : ∑ r ∈ E, D.mass r ≤ (((A.map (specialWidth e b L A)).sum : ℚ) : ℝ) := by
      rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ hAnd, hAset]
      exact Finset.sum_le_sum fun r hr => hwidth r hr
    have hR := (Rat.cast_le (K := ℝ)).mpr hnum
    simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_mul] at hR
    linarith
  · subst e
    subst b
    have hEid : E = {9, 10, 11, 12} := by rw [← hAset, hAid]; decide
    have h9 : 9 ∈ E := by rw [hEid]; decide
    have h10 : 10 ∈ E := by rw [hEid]; decide
    have h11 : 11 ∈ E := by rw [hEid]; decide
    have h12 : 12 ∈ E := by rw [hEid]; decide
    have h8 : 8 ∈ L := by rw [hLid]; decide
    -- The word with one occurrence of each label meets the tail at 8.
    have hpair := pair_mass_le D hP hu ha hH h9 h10 (hLf 8 h8) hb (by decide)
    have hw11 := hwidth 11 h11
    have hw12 := hwidth 12 h12
    rw [hLid, hAid] at hw11 hw12
    have hc11 : specialWidth 13 1 [0, 8, 9, 10, 11, 12] [9, 10, 11, 12] 11 = 5 / 36 := by
      decide +kernel
    have hc12 : specialWidth 13 1 [0, 8, 9, 10, 11, 12] [9, 10, 11, 12] 12 = 2 / 9 := by
      decide +kernel
    rw [hc11] at hw11
    rw [hc12] at hw12
    have hsum := congrArg (fun F : Finset ℕ => ∑ x ∈ F, D.mass x) hEid
    rw [hsum, Finset.sum_insert (by decide : 9 ∉ ({10, 11, 12} : Finset ℕ)),
      Finset.sum_insert (by decide : 10 ∉ ({11, 12} : Finset ℕ)),
      Finset.sum_insert (by decide : 11 ∉ ({12} : Finset ℕ)), Finset.sum_singleton]
    norm_num at hw11 hw12 ⊢
    linarith

private theorem special_prime {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {e : ℕ} (he : Nat.Prime e) (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a)
    {T : Finset (ZMod e)} {b : ZMod e} (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : b ∉ T + T)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r (1 / 2 - a))
    (hcheck : (specialTails e 1).all (specialTailOK e 1) = true) : P (11 / 36) ≤ 33 / 598 := by
  classical
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
  let _ : Fact (Nat.Prime e) := ⟨he⟩
  let _ : NeZero e := ⟨he.ne_zero⟩
  have hbunit : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
  let u : ℕ := (b⁻¹).val
  have huval : (u : ZMod e) = b⁻¹ := ZMod.natCast_zmod_val _
  have hu : IsUnit (u : ZMod e) := by rw [huval]; exact hbunit.inv
  have hub : (u : ZMod e) * b = 1 := by rw [huval, ZMod.inv_mul_of_unit _ hbunit]
  let L := T.image (fun r => (u : ZMod e) * r)
  have hL₀ : 0 ∈ L := Finset.mem_image.mpr ⟨0, hT₀, mul_zero _⟩
  have hL : 2 * L.card + 1 = e := by
    rw [show L.card = T.card from
      Finset.card_image_of_injective _ (fun _ _ h => hu.mul_left_cancel h), hT]
  have hmiss' : ((1 : ℕ) : ZMod e) ∉ L + L := by
    intro ht
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    apply hmiss
    refine Finset.mem_add.mpr ⟨r, hr, s, hs, hu.mul_left_cancel ?_⟩
    rw [mul_add, hub, hxy, Nat.cast_one]
  have htail' (r : ZMod e) (hr : r ∈ L) : ProfileTail U S (u : ZMod e) r (1 / 2 - a) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    intro ε hε
    filter_upwards [htail t ht ε hε] with n hn z hz hheight
    exact hn z (by simpa only [one_mul] using hu.mul_left_cancel hz) hheight
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = ((1 : ℕ) : ZMod e) :=
    hb.mono fun _ hn => by rw [hn, hub, Nat.cast_one]
  exact special_normalized (b := 1) hP hu ha hL₀ hL hmiss' htail' hb' hcheck

private theorem special_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha : 1 / 25 ≤ a)
    {T : Finset (ZMod 9)} {b : ZMod 9} (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = 9) (hmiss : b ∉ T + T)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod 9) r (1 / 2 - a)) : P (11 / 36) ≤ 33 / 598 := by
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
  obtain ⟨n, hcn, hbn⟩ := (hclass.and hb).exists
  have hn₃ := Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 4620).trans hcn)
  have hres := congrArg ZMod.val hbn
  rw [ZMod.val_natCast] at hres
  have hbmod : b.val % 3 = 0 := by rw [← hres, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), hn₃]
  have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb₀ ((ZMod.val_eq_zero b).mp h)
  have hblt := b.val_lt
  have hcheck : (specialTails 9 b.val).all (specialTailOK 9 b.val) = true := by
    rcases (show b.val = 3 ∨ b.val = 6 by omega) with hbval | hbval
    · rw [hbval]; exact nineThree_ok
    · rw [hbval]; exact nineSix_ok
  have h1 : IsUnit ((1 : ℕ) : ZMod 9) := by simp
  refine special_normalized (u := 1) (b := b.val) hP h1 ha hT₀ hT ?_ ?_ ?_ hcheck
  · simpa only [ZMod.natCast_zmod_val] using hmiss
  · simpa only [Nat.cast_one] using htail
  · simpa only [Nat.cast_one, one_mul, ZMod.natCast_zmod_val] using hb

/-- The three exceptional doubled orders satisfy the order-thirteen width cap. -/
theorem thirteen_doubled_special : ThirteenDoubledSpecial := by
  intro e he U S P a hP hclass ha L b hL₀ hL hmiss hb htail
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact special_nine hP hclass ha hL₀ hL hmiss hb htail
  · exact special_prime (by decide : Nat.Prime 13) hP ha hL₀ hL hmiss hb htail thirteenOne_ok
  · exact special_prime (by decide : Nat.Prime 17) hP ha hL₀ hL hmiss hb htail seventeenOne_ok

/-- The order-thirteen shell and growth range on multiples of 4620. -/
theorem thirteen_bound {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) :
    ScaledPrefixBound 4620 s (Row26.bound s) ((4 * s - 1) / 5)
      (min (631 / 10000) (8 * Row26.bound s / 7)) :=
  thirteen_of_special thirteen_doubled_special hs₀ hs₁

/-- The terminal range on multiples of 4620 follows from its sixth- and ninth-power estimates. -/
theorem terminal4620_of_powers {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (hpowers : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) →
      max (623 / 10000) ((9 * s - 1) / 28) ≤ a → a ≤ 327 / 5000 → Row26.bound s < P s →
      (36 * Row26.bound s ≤ 31 * a → windowMass P a (s - 2 * a) ≤ a / 6) ∧
      windowMass P a (s - 3 * a) ≤ (7 / 60) * a ∧
      (127 / 2000 ≤ a → windowMass P a (s - 3 * a) ≤ a / 9)) :
    ScaledPrefixBound 4620 s (Row26.bound s) (max (623 / 10000) ((9 * s - 1) / 28))
      (327 / 5000) := by
  refine terminal4620 hs₀ hs₁ fun U S P a hP hD ha ha' hex => ?_
  obtain ⟨hsix, hnine, hstrong⟩ := hpowers U S P a hP hD ha ha' hex
  have hlow := (le_max_left (623 / 10000) ((9 * s - 1) / 28)).trans ha
  exact ⟨thirteen_doubled thirteen_doubled_special hP hD (by linarith) hs₀ hs₁ hex, hsix, hnine, hstrong⟩

end Erdos361.G27
