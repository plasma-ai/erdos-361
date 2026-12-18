module

public import Erdos361.Certificates.Row3Doubled.Checker
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.Certificates.Row3Doubled.Cover
import Erdos361.UpperBound.Rows.Row3.StepCharge
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the supports of the step doubled pair at orders 9 and 17

The exceptional orders of the doubled pair at `a₀ = 11/500`: at orders `9` and `17` the widths
of anchor A15's exceptional checker bound the label masses (`mass_le_labelWidth`), and the
certificate `Certificates.Row3Doubled.support_cap` bounds their sum for every valid tail and
set of occupied labels, or lists a repair. A pair repair bounds the two label masses together
by `2c - ℓ` through their word (`pair_mass_le`); a charge repair bounds the zero label and a
label with three copies on the target together by `c - a₀ + a₀/3` (`step_zero_charge`). The
target is `3` or `6` at order `9` and is normalized to `1` by a unit at order `17`. -/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.Row3

open Shared T6 A15
open Certificates.Row3Doubled (allowed budU capU cutU floorU labelWidth minU pairU pureMult
  pureWidth repairOK support_cap tailHit tailMult tailValid unitW widthTotal)

/-! ## The units -/

private theorem scale_pos : (0 : ℝ) < unitW := by norm_num [unitW]

private theorem cutU_cast : (cutU : ℝ) = (unitW : ℝ) * (67 / 220) := by norm_num [cutU, unitW]

private theorem minU_cast : (minU : ℝ) = (unitW : ℝ) * (11 / 500) := by norm_num [minU, unitW]

private theorem capU_cast : (capU : ℝ) = (unitW : ℝ) * (3 / 55) := by norm_num [capU, unitW]

private theorem budget_div_cast {h : ℕ} (hh : 0 < h) (hmax : h ≤ 23) :
    ((budU / h : ℕ) : ℝ) = (unitW : ℝ) * ((261 / 500) / h) := by
  interval_cases h <;> norm_num [budU, unitW]

private theorem reciprocal_cast {h : ℕ} (hh : 0 < h) (hmax : h ≤ 23) :
    ((unitW / h : ℕ) : ℝ) = (unitW : ℝ) * (1 / h) := by
  interval_cases h <;> norm_num [unitW]

private theorem sub_le_cast_sub (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  have h : (x : ℝ) ≤ (y : ℝ) + ((x - y : ℕ) : ℝ) :=
    by exact_mod_cast (show x ≤ y + (x - y) by omega)
  linarith only [h]

private theorem tailHit_iff {e b x : ℕ} {T : List ℕ} :
    tailHit e b T x = true ↔ ∃ t ∈ T, (x + t) % e = b := by
  rw [tailHit, List.any_eq_true]
  exact exists_congr fun t => and_congr_right fun _ => beq_iff_eq

private theorem positive_find_getD {L : List ℕ} {p : ℕ → Bool}
    (hp : 0 < (L.find? p).getD 0) : (L.find? p).getD 0 ∈ L ∧ p ((L.find? p).getD 0) := by
  cases h : L.find? p with
  | none => simp [h] at hp
  | some k => exact ⟨List.mem_of_find?_eq_some h, (List.find?_eq_some_iff_append.mp h).1⟩

private theorem cast_sum_hits {e b x t : ℕ} (h : (x + t) % e = b) :
    (x : ZMod e) + (t : ZMod e) = (b : ZMod e) := by
  rw [← Nat.cast_add, ← ZMod.natCast_mod, h]

/-! ## The label widths -/

private theorem floor_le_scaled_height {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e u b r : ℕ} {E : Finset ℕ} {T : List ℕ}
    (D : DenseMassData U S P a (67 / 220) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (ha : (11 / 500 : ℝ) ≤ a) (he : e ≤ 23)
    (hbudget : (261 / 500 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e)) (hr : r ∈ E) :
    (floorU e b T r : ℝ) ≤ (unitW : ℝ) * D.height r := by
  let k := tailMult e b T r
  change (max minU (budU / k) : ℕ) ≤ (unitW : ℝ) * D.height r
  rw [Nat.cast_max, minU_cast]
  have hheight := first_height_ge_minimum D hP hr
  refine max_le (mul_le_mul_of_nonneg_left (ha.trans hheight) scale_pos.le) ?_
  by_cases hk : k = 0
  · rw [hk, Nat.div_zero, Nat.cast_zero]
    exact mul_nonneg scale_pos.le (D.height_mem r hr).1
  · have hpos := Nat.pos_of_ne_zero hk
    have hh := positive_find_getD
      (L := List.range' 1 e) (p := fun h => tailHit e b T (h * r)) hpos
    have hkMem : k ∈ List.range' 1 e := hh.1
    have hle : k ≤ 23 := by have hmem := List.mem_range'_1.mp hkMem; omega
    obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp hh.2
    change (k * r + t) % e = b at hmod
    have hres : (∑ _ : Fin k, (r : ZMod e)) + (t : ZMod e) = (b : ZMod e) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul] using
        (cast_sum_hits hmod : ((k * r : ℕ) : ZMod e) + (t : ZMod e) = (b : ZMod e))
    have hcost : (261 / 500 : ℝ) ≤ (k : ℝ) * D.height r := hbudget.trans (by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        first_word_ge_of_tail D hP hu hH (htail t ht) hb (fun _ : Fin k => r) (fun _ => hr) hres)
    have hkR : (0 : ℝ) < k := by exact_mod_cast hpos
    rw [budget_div_cast hpos hle]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hkR).mpr (by simpa only [mul_comm] using hcost))
      scale_pos.le

/-- The width of an occupied label bounds its scaled mass at every order through `23`. -/
theorem mass_le_labelWidth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e u b r : ℕ} {E : Finset ℕ} {T A : List ℕ}
    (D : DenseMassData U S P a (67 / 220) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (ha : (11 / 500 : ℝ) ≤ a) (he₄ : 4 ≤ e)
    (he : e ≤ 23) (hbudget : (261 / 500 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hA : ∀ z ∈ A, z ∈ E) (hr : r ∈ E) :
    (unitW : ℝ) * D.mass r ≤ (labelWidth e b T A r : ℝ) := by
  let f := floorU e b T r
  have hf := floor_le_scaled_height D hP hu hH ha he hbudget htail hb hr
  have hpack : (unitW : ℝ) * D.mass r ≤ ((cutU - f : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (D.packing r hr) scale_pos.le
    have hsub := sub_le_cast_sub cutU f
    rw [cutU_cast] at hsub
    change (f : ℝ) ≤ (unitW : ℝ) * D.height r at hf
    linarith only [h, hf, hsub]
  have hpure : (unitW : ℝ) * D.mass r ≤ (pureWidth e b r f : ℝ) := by
    let k := pureMult e b r
    change (unitW : ℝ) * D.mass r ≤
      ((if k = 0 then cutU - f else max (cutU - unitW / k) (unitW / k - f) : ℕ) : ℝ)
    by_cases hk : k = 0
    · simpa only [ite_eq_left hk] using hpack
    · rw [ite_eq_right hk, Nat.cast_max]
      have hpos := Nat.pos_of_ne_zero hk
      have hkdata := positive_find_getD
        (L := List.range' 4 (e - 3)) (p := fun h => (h * r) % e == b) hpos
      have hkMem : k ∈ List.range' 4 (e - 3) := hkdata.1
      have hrange := List.mem_range'_1.mp hkMem
      have hle : k ≤ 23 := by omega
      have hhit : (k : ZMod e) * (r : ZMod e) = (b : ZMod e) := by
        have hmod : (k * r) % e = b := beq_iff_eq.mp hkdata.2
        rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod]
      let q : ℝ := (f : ℝ) / unitW
      have hq : q ≤ D.height r :=
        (div_le_iff₀ scale_pos).mpr (by simpa [mul_comm] using hf)
      have hw := width_le_symmetric D hP (by norm_num) (by omega : 0 < e) (by omega : 2 ≤ k) hu
        hb hr hq hhit
      have hw' := mul_le_mul_of_nonneg_left hw scale_pos.le
      rw [mul_max_of_nonneg _ _ scale_pos.le] at hw'
      refine hw'.trans (max_le_max ?_ ?_)
      · have h := sub_le_cast_sub cutU (unitW / k)
        rw [cutU_cast, reciprocal_cast hpos hle] at h
        linarith only [h]
      · have h := sub_le_cast_sub (unitW / k) f
        rw [reciprocal_cast hpos hle] at h
        have hqeq : (unitW : ℝ) * q = f := by
          dsimp [q]
          exact mul_div_cancel₀ _ scale_pos.ne'
        linarith only [h, hqeq]
  have hbase : (unitW : ℝ) * D.mass r ≤ (min (cutU - f) (pureWidth e b r f) : ℕ) := by
    rw [Nat.cast_min]
    exact le_min hpack hpure
  unfold labelWidth
  by_cases hpair : A.any (fun s => tailHit e b T (r + s)) = true
  · rw [ite_eq_left hpair, Nat.cast_min]
    refine le_min hbase ?_
    obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hpair
    obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp h
    have hcast : (r : ZMod e) + (s : ZMod e) + (t : ZMod e) = (b : ZMod e) := by
      rw [← Nat.cast_add r s]
      exact cast_sum_hits hmod
    have hres : (∑ i : Fin 2, ((![r, s] : Fin 2 → ℕ) i : ZMod e)) + (t : ZMod e) =
        (b : ZMod e) := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hcast
    have hword := first_word_ge_of_tail D hP hu hH (htail t ht) hb ![r, s]
      (fun i => by fin_cases i <;> first | exact hr | exact hA s hs) hres
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hword
    have hm : D.mass r ≤ 2 * (67 / 220 : ℝ) - 261 / 500 := by
      linarith only [hword, hbudget, D.packing r hr, D.packing s (hA s hs), D.mass_nonneg s]
    have hp := mul_le_mul_of_nonneg_left hm scale_pos.le
    norm_num [pairU, budU, cutU, unitW] at hp ⊢
    exact hp
  · simpa only [ite_eq_right hpair] using hbase

/-! ## The repairs -/

private theorem pair_mass_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e u b r s : ℕ} {E : Finset ℕ} {T : List ℕ}
    (D : DenseMassData U S P a (67 / 220) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (hbudget : (261 / 500 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e)) (hr : r ∈ E) (hs : s ∈ E)
    (hhit : tailHit e b T (r + s) = true) :
    (unitW : ℝ) * (D.mass r + D.mass s) ≤ (pairU : ℝ) := by
  obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp hhit
  have hcast : (r : ZMod e) + (s : ZMod e) + (t : ZMod e) = (b : ZMod e) := by
    rw [← Nat.cast_add r s]
    exact cast_sum_hits hmod
  have hres : (∑ i : Fin 2, ((![r, s] : Fin 2 → ℕ) i : ZMod e)) + (t : ZMod e) =
      (b : ZMod e) := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hcast
  have hword := first_word_ge_of_tail D hP hu hH (htail t ht) hb ![r, s]
    (fun i => by fin_cases i <;> first | exact hr | exact hs) hres
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hword
  have hm : D.mass r + D.mass s ≤ 2 * (67 / 220 : ℝ) - 261 / 500 := by
    linarith only [hword, hbudget, D.packing r hr, D.packing s hs]
  have hp := mul_le_mul_of_nonneg_left hm scale_pos.le
  norm_num [pairU, budU, cutU, unitW] at hp ⊢
  exact hp

private theorem charge_mass_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e u b r : ℕ} {E : Finset ℕ} {T : List ℕ}
    (D : DenseMassData U S P a (67 / 220) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (ha : (11 / 500 : ℝ) ≤ a) (he : e ≤ 23)
    (hbudget : (261 / 500 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e)) (hr : r ∈ E)
    (hhit : (3 * r) % e = b) (hfloor : unitW < 3 * floorU e b T r + cutU) :
    (unitW : ℝ) * (D.mass 0 + D.mass r) ≤ (((cutU - minU) + minU / 3 : ℕ) : ℝ) := by
  have hf := floor_le_scaled_height D hP hu hH ha he hbudget htail hb hr
  have hfR : (unitW : ℝ) < 3 * floorU e b T r + cutU := by exact_mod_cast hfloor
  rw [cutU_cast] at hfR
  have hheight : 1 < 3 * D.height r + 67 / 220 := by
    have h : (unitW : ℝ) * 1 < (unitW : ℝ) * (3 * D.height r + 67 / 220) := by
      linarith only [hfR, hf]
    exact lt_of_mul_lt_mul_left h scale_pos.le
  have hcharge := step_zero_charge D hP hu hr hb hhit hheight
  have hz : D.mass 0 ≤ (67 / 220 - 11 / 500 : ℝ) :=
    D.zero_mass.trans (sub_le_sub_left (le_min ha (by norm_num)) _)
  have hm : D.mass 0 + D.mass r ≤ (67 / 220 - 11 / 500 : ℝ) + (11 / 500) / 3 := by
    linarith only [hcharge, hz]
  have hp := mul_le_mul_of_nonneg_left hm scale_pos.le
  norm_num [cutU, minU, unitW] at hp ⊢
  exact hp

private theorem filter_sum_le {A : List ℕ} {E : Finset ℕ} {f : ℕ → ℕ} {g : ℕ → ℝ}
    (hAnd : A.Nodup) (hAset : A.toFinset = E) (q : ℕ → Bool) (hg : ∀ x ∈ E, g x ≤ f x) :
    ∑ x ∈ E.filter (fun x => q x = true), g x ≤ (((A.filter q).map f).sum : ℕ) := by
  rw [← List.sum_toFinset f (hAnd.filter q), Nat.cast_sum, List.toFinset_filter, hAset]
  exact Finset.sum_le_sum fun x hx => hg x (Finset.mem_filter.mp hx).1

/-! ## The supports -/

/-- **A checked support.** At an order `4 ≤ e ≤ 23` with full tails from `H ≤ 1 - ℓ` of a tail
support `T ∋ 0` of `(e - 1)/2` labels at the target `b ∉ T + T`, if every valid tail and set of
occupied labels fits by its widths or passes a repair, then `P(c) ≤ μ`. -/
theorem profile_le_of_step_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e u b : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (67 / 220) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (he₄ : 4 ≤ e) (he : e ≤ 23) (hE : E ⊆ Finset.Ioo 0 e)
    (hH : 0 ≤ H) (ha : 11 / 500 ≤ a) (hbudget : (261 / 500 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hmiss : (b : ZMod e) ∉ T + T) (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) t H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hcheck : ∀ L A : List ℕ, L <+ List.range e → tailValid e b L = true →
      A <+ allowed e b L → widthTotal e b L A ≤ e * capU ∨ ∃ r s, repairOK e b L A r s = true) :
    P (67 / 220) ≤ 3 / 55 := by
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
  have hAllowed {r : ℕ} (hr : r ∈ E) : r ∈ allowed e b L := by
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
      linarith only [h, hbudget, (D.height_mem r hr).2]
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨ht.1, by omega⟩, by simp [hh]⟩
  let A := (allowed e b L).filter fun r => decide (r ∈ E)
  have hA {r : ℕ} : r ∈ A ↔ r ∈ E := by
    exact List.mem_filter.trans
      ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hAllowed h, decide_eq_true h⟩⟩
  have hAnd : A.Nodup := ((List.nodup_range' (step := 1)).filter _).filter _
  have hAset : A.toFinset = E := Finset.ext fun r => List.mem_toFinset.trans hA
  have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL ht)
  have hAf (z : ℕ) (hz : z ∈ A) := hA.mp hz
  have hwidth (r : ℕ) (hr : r ∈ E) : (unitW : ℝ) * D.mass r ≤ (labelWidth e b L A r : ℝ) :=
    mass_le_labelWidth D hP hu hH ha he₄ he hbudget hLf hb hAf hr
  have hzero : 0 ∉ E := fun h => (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  have hz : (unitW : ℝ) * D.mass 0 ≤ ((cutU - minU : ℕ) : ℝ) := by
    have hm := D.zero_mass.trans
      (sub_le_sub_left (le_min ha (by norm_num : (11 / 500 : ℝ) ≤ 67 / 220)) _)
    have hh := mul_le_mul_of_nonneg_left hm scale_pos.le
    norm_num [unitW, cutU, minU] at hh ⊢
    exact hh
  have htotal : (e : ℝ) * P (67 / 220) = D.mass 0 + ∑ r ∈ E, D.mass r := by
    rw [D.total, Finset.sum_insert hzero]
  have hfinish {x : ℝ} (hx : (unitW : ℝ) * ((e : ℝ) * P (67 / 220)) ≤ x)
      (hcap : x ≤ ((e * capU : ℕ) : ℝ)) : P (67 / 220) ≤ 3 / 55 := by
    have hp := hx.trans hcap
    rw [Nat.cast_mul, capU_cast, mul_left_comm (e : ℝ) (unitW : ℝ)] at hp
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hp scale_pos)
      (by exact_mod_cast NeZero.pos e)
  rcases hcheck L A List.filter_sublist hvalid List.filter_sublist with hnum | ⟨r, s, hrep⟩
  · have hpacking := Finset.sum_le_sum (s := E) fun r hr => hwidth r hr
    have hsum := List.sum_toFinset (labelWidth e b L A) hAnd
    rw [hAset] at hsum
    rw [← Finset.mul_sum, ← Nat.cast_sum, hsum] at hpacking
    refine hfinish ?_ (Nat.cast_le.mpr hnum)
    rw [htotal, mul_add, widthTotal, Nat.cast_add]
    exact add_le_add hz hpacking
  · unfold repairOK at hrep
    by_cases hs : s = 0
    · simp only [hs, ite_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq,
        decide_eq_true_eq] at hrep
      obtain ⟨⟨⟨hrA, hhit⟩, hfloor⟩, hnum⟩ := hrep
      have hr : r ∈ E := hA.mp hrA
      have hcharge := charge_mass_le D hP hu hH ha he hbudget hLf hb hr hhit hfloor
      have hrest := filter_sum_le (g := fun x => (unitW : ℝ) * D.mass x) hAnd hAset
        (fun x => x != r) hwidth
      have hset : E.filter (fun x => ¬ (x != r) = true) = {r} := by
        ext x
        simp only [Finset.mem_filter, bne_iff_ne, ne_eq, not_not, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
      have hsplit := Finset.sum_filter_add_sum_filter_not E (fun x => (x != r) = true)
        (fun x => (unitW : ℝ) * D.mass x)
      rw [hset, Finset.sum_singleton] at hsplit
      refine hfinish ?_ (Nat.cast_le.mpr hnum)
      rw [htotal, mul_add, Finset.mul_sum, ← hsplit, Nat.cast_add]
      linarith only [hcharge, hrest]
    · simp only [hs, ite_false, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq,
        decide_eq_true_eq] at hrep
      obtain ⟨⟨⟨⟨hrA, hsA⟩, hrs⟩, hhit⟩, hnum⟩ := hrep
      have hr : r ∈ E := hA.mp hrA
      have hs' : s ∈ E := hA.mp hsA
      have hpair := pair_mass_le D hP hu hH hbudget hLf hb hr hs' hhit
      have hrest := filter_sum_le (g := fun x => (unitW : ℝ) * D.mass x) hAnd hAset
        (fun x => x != r && x != s) hwidth
      have hset : E.filter (fun x => ¬ (x != r && x != s) = true) = {r, s} := by
        ext x
        simp only [Finset.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, not_not,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h⟩
          by_cases hx : x = r
          · exact Or.inl hx
          · exact Or.inr (h hx)
        · rintro (rfl | rfl)
          · exact ⟨hr, fun h => (h rfl).elim⟩
          · exact ⟨hs', fun _ => rfl⟩
      have hsplit := Finset.sum_filter_add_sum_filter_not E (fun x => (x != r && x != s) = true)
        (fun x => (unitW : ℝ) * D.mass x)
      rw [hset, Finset.sum_pair hrs] at hsplit
      refine hfinish ?_ (Nat.cast_le.mpr hnum)
      rw [htotal, mul_add, Finset.mul_sum, ← hsplit, Nat.cast_add, Nat.cast_add]
      linarith only [hz, hpair, hrest]

end Erdos361.Row3
