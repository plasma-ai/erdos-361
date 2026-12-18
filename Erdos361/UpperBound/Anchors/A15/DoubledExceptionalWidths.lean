module

public import Erdos361.UpperBound.Anchors.A15.DoubledExceptionalChecker
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical bounds for the exceptional doubled widths -/

@[expose] public section

open Filter

namespace Erdos361.A15

open Shared T6

/-- Read a complementary tail label from the integer residue test. -/
theorem exceptionalTailHit_iff {e b x : ℕ} {T : List ℕ} :
    exceptionalTailHit e b T x = true ↔ ∃ t ∈ T, (x + t) % e = b := by
  rw [exceptionalTailHit, List.any_eq_true]
  exact exists_congr fun t => and_congr_right fun _ => Iff.of_eq Nat.beq_eq

private theorem positive_find_getD {L : List ℕ} {p : ℕ → Bool}
    (hp : 0 < (L.find? p).getD 0) : (L.find? p).getD 0 ∈ L ∧ p ((L.find? p).getD 0) := by
  cases h : L.find? p with
  | none => simp [h] at hp
  | some k => exact ⟨List.mem_of_find?_eq_some h, (List.find?_eq_some_iff_append.mp h).1⟩

/-- The cutoff units are exact. -/
theorem exceptionalCutoffUnits_cast :
    (exceptionalCutoffUnits : ℝ) = (exceptionalWidthScale : ℝ) * (921 / 3080) := by
  norm_num [exceptionalCutoffUnits, exceptionalWidthScale]

/-- The minimum scale units are exact. -/
theorem exceptionalMinimumUnits_cast :
    (exceptionalMinimumUnits : ℝ) = (exceptionalWidthScale : ℝ) * (27 / 1000) := by
  norm_num [exceptionalMinimumUnits, exceptionalWidthScale]

/-- The complementary budget units are exact. -/
theorem exceptionalBudgetUnits_cast :
    (exceptionalBudgetUnits : ℝ) = (exceptionalWidthScale : ℝ) * (527 / 1000) := by
  norm_num [exceptionalBudgetUnits, exceptionalWidthScale]

/-- All-420 anchor benchmark in the common denominator. -/
theorem exceptionalCapUnits_cast :
    (exceptionalCapUnits : ℝ) = (exceptionalWidthScale : ℝ) * (3 / 56) := by
  norm_num [exceptionalCapUnits, exceptionalWidthScale]

private theorem exceptional_scale_pos : 0 < (exceptionalWidthScale : ℝ) := by norm_num [exceptionalWidthScale]

private theorem budget_div_cast {h : ℕ} (hh : 0 < h) (hmax : h ≤ 19) :
    ((exceptionalBudgetUnits / h : ℕ) : ℝ) = (exceptionalWidthScale : ℝ) * ((527 / 1000) / h) := by
  interval_cases h <;> norm_num [exceptionalBudgetUnits, exceptionalWidthScale]

private theorem reciprocal_cast {h : ℕ} (hh : 0 < h) (hmax : h ≤ 19) :
    ((exceptionalWidthScale / h : ℕ) : ℝ) = (exceptionalWidthScale : ℝ) * (1 / h) := by
  interval_cases h <;> norm_num [exceptionalWidthScale]

private theorem sub_le_cast_sub (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  have h : (x : ℝ) ≤ (y : ℝ) + ((x - y : ℕ) : ℝ) :=
    by exact_mod_cast (show x ≤ y + (x - y) by omega)
  linarith only [h]

/-- Transfer a checked integer residue hit into the quotient. -/
theorem exceptional_cast_sum_hits {e b x t : ℕ} (h : (x + t) % e = b) :
    (x : ZMod e) + (t : ZMod e) = (b : ZMod e) := by
  rw [← Nat.cast_add, ← ZMod.natCast_mod, h]

/-- A checked tail hit bounds the sum of the physical masses of the labels
in the word. Repeated labels count with multiplicity. -/
theorem exceptional_tail_word_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e u b k t : ℕ} {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (htail : ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (w : Fin k → ℕ) (hw : ∀ i, w i ∈ E) (hmod : ((∑ i, w i) + t) % e = b) :
    ∑ i, D.mass (w i) ≤ (k : ℝ) * (921 / 3080) - 527 / 1000 := by
  have hres : (∑ i, (w i : ZMod e)) + (t : ZMod e) = (b : ZMod e) := by
    rw [← Nat.cast_sum]
    exact exceptional_cast_sum_hits hmod
  have hwidth := word_width_le_of_tail D hP hu hH htail hb w hw hres
  linarith only [hwidth, hbudget]

/-- A repeated occupied label pays the complementary tail budget when it hits the target. -/
theorem exceptional_tail_repetition_height {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e u b r t k : ℕ} {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (htail : ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hr : r ∈ E) (hh : (k * r + t) % e = b) : (527 / 1000 : ℝ) ≤ (k : ℝ) * D.height r := by
  have hres : (∑ _ : Fin k, (r : ZMod e)) + (t : ZMod e) = (b : ZMod e) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] using
      (exceptional_cast_sum_hits hh : ((k * r : ℕ) : ZMod e) + (t : ZMod e) = (b : ZMod e))
  exact hbudget.trans (by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      first_word_ge_of_tail D hP hu hH htail hb (fun _ : Fin k => r) (fun _ => hr) hres)

private theorem floor_le_scaled_height {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e u b r : ℕ} {E : Finset ℕ} {T : List ℕ}
    (D : DenseMassData U S P a (921 / 3080) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (ha : (27 / 1000 : ℝ) ≤ a) (he : e ≤ 19)
    (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e)) (hr : r ∈ E) :
    (exceptionalFloor e b T r : ℝ) ≤ (exceptionalWidthScale : ℝ) * D.height r := by
  let k := exceptionalTailMultiplicity e b T r
  change (max exceptionalMinimumUnits (exceptionalBudgetUnits / k) : ℕ) ≤
    (exceptionalWidthScale : ℝ) * D.height r
  rw [Nat.cast_max, exceptionalMinimumUnits_cast]
  have hheight := first_height_ge_minimum D hP hr
  refine max_le (mul_le_mul_of_nonneg_left (ha.trans hheight) exceptional_scale_pos.le) ?_
  by_cases hk : k = 0
  · rw [hk, Nat.div_zero, Nat.cast_zero]
    exact mul_nonneg exceptional_scale_pos.le (D.height_mem r hr).1
  · have hpos := Nat.pos_of_ne_zero hk
    have hh := positive_find_getD
      (L := List.range' 1 e) (p := fun h => exceptionalTailHit e b T (Nat.mul h r)) hpos
    have hkMem : k ∈ List.range' 1 e := hh.1
    have hle : k ≤ 19 := by have hmem := List.mem_range'_1.mp hkMem; omega
    obtain ⟨t, ht, hmod⟩ := exceptionalTailHit_iff.mp hh.2
    change (k * r + t) % e = b at hmod
    have hcost := exceptional_tail_repetition_height D hP hu hH hbudget (htail t ht) hb hr hmod
    have hkR : (0 : ℝ) < k := by exact_mod_cast hpos
    rw [budget_div_cast hpos hle]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hkR).mpr (by simpa only [mul_comm] using hcost))
      exceptional_scale_pos.le

/-- The exact integer exceptional width bounds the scaled physical mass of
an occupied label at every modulus through nineteen. -/
theorem exceptional_mass_le_label_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e u b r : ℕ} {E : Finset ℕ} {T A : List ℕ}
    (D : DenseMassData U S P a (921 / 3080) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (ha : (27 / 1000 : ℝ) ≤ a) (he₄ : 4 ≤ e) (he : e ≤ 19)
    (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) (t : ZMod e) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hA : ∀ z ∈ A, z ∈ E) (hr : r ∈ E) :
    (exceptionalWidthScale : ℝ) * D.mass r ≤ (exceptionalLabelWidth e b T A r : ℝ) := by
  let f := exceptionalFloor e b T r
  have hf := floor_le_scaled_height D hP hu hH ha he hbudget htail hb hr
  have hpack : (exceptionalWidthScale : ℝ) * D.mass r ≤ ((exceptionalCutoffUnits - f : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (D.packing r hr) exceptional_scale_pos.le
    have hsub := sub_le_cast_sub exceptionalCutoffUnits f
    rw [exceptionalCutoffUnits_cast] at hsub
    change (f : ℝ) ≤ (exceptionalWidthScale : ℝ) * D.height r at hf
    linarith only [h, hf, hsub]
  have hpure : (exceptionalWidthScale : ℝ) * D.mass r ≤ (exceptionalPureWidth e b r f : ℝ) := by
    let k := exceptionalPureMultiplicity e b r
    change (exceptionalWidthScale : ℝ) * D.mass r ≤
      ((if k = 0 then exceptionalCutoffUnits - f
        else max (exceptionalCutoffUnits - exceptionalWidthScale / k) (exceptionalWidthScale / k - f) : ℕ) : ℝ)
    by_cases hk : k = 0
    · simpa only [ite_eq_left hk] using hpack
    · rw [ite_eq_right hk, Nat.cast_max]
      have hpos := Nat.pos_of_ne_zero hk
      have hkdata := positive_find_getD
        (L := List.range' 4 (e - 3)) (p := fun h => Nat.beq (Nat.mod (Nat.mul h r) e) b) hpos
      have hkMem : k ∈ List.range' 4 (e - 3) := hkdata.1
      have hrange := List.mem_range'_1.mp hkMem
      have hle : k ≤ 19 := by omega
      have hkR : (0 : ℝ) < k := by exact_mod_cast hpos
      have hhit : (k : ZMod e) * (r : ZMod e) = (b : ZMod e) := by
        have hmod : (k * r) % e = b := Nat.beq_eq.mp hkdata.2
        rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod]
      let q : ℝ := (f : ℝ) / exceptionalWidthScale
      have hq : q ≤ D.height r := (div_le_iff₀ exceptional_scale_pos).mpr (by simpa [mul_comm] using hf)
      have hw := width_le_symmetric D hP (by norm_num) (by omega : 0 < e) (by omega : 2 ≤ k) hu hb hr hq hhit
      have hw' := mul_le_mul_of_nonneg_left hw exceptional_scale_pos.le
      rw [mul_max_of_nonneg _ _ exceptional_scale_pos.le] at hw'
      refine hw'.trans (max_le_max ?_ ?_)
      · have h := sub_le_cast_sub exceptionalCutoffUnits (exceptionalWidthScale / k)
        rw [exceptionalCutoffUnits_cast, reciprocal_cast hpos hle] at h
        linarith only [h]
      · have h := sub_le_cast_sub (exceptionalWidthScale / k) f
        rw [reciprocal_cast hpos hle] at h
        have hqeq : (exceptionalWidthScale : ℝ) * q = f := by
          dsimp [q]; exact mul_div_cancel₀ _ exceptional_scale_pos.ne'
        linarith only [h, hqeq]
  have hbase : (exceptionalWidthScale : ℝ) * D.mass r ≤
      (min (exceptionalCutoffUnits - f) (exceptionalPureWidth e b r f) : ℕ) := by
    rw [Nat.cast_min]
    exact le_min hpack hpure
  unfold exceptionalLabelWidth
  simp only [Nat.sub_eq]
  by_cases hpair : A.any (fun s => exceptionalTailHit e b T (Nat.add r s))
  · rw [ite_eq_left hpair, Nat.cast_min]
    refine le_min hbase ?_
    obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hpair
    obtain ⟨t, ht, hmod⟩ := exceptionalTailHit_iff.mp h
    have hcast : (r : ZMod e) + (s : ZMod e) + (t : ZMod e) = (b : ZMod e) := by
      rw [← Nat.cast_add r s]
      exact exceptional_cast_sum_hits hmod
    have hres : (∑ i : Fin 2, ((![r, s] : Fin 2 → ℕ) i : ZMod e)) + (t : ZMod e) = (b : ZMod e) := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hcast
    have hword := first_word_ge_of_tail D hP hu hH (htail t ht) hb ![r, s]
      (fun i => by fin_cases i <;> first | exact hr | exact hA s hs) hres
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hword
    have hm : D.mass r ≤ 2 * (921 / 3080 : ℝ) - 527 / 1000 := by
      linarith only [hword, hbudget, D.packing r hr, D.packing s (hA s hs), D.mass_nonneg s]
    have hp := mul_le_mul_of_nonneg_left hm exceptional_scale_pos.le
    norm_num [exceptionalPairWidth, exceptionalBudgetUnits, exceptionalCutoffUnits, exceptionalWidthScale] at hp ⊢
    exact hp
  · simpa only [ite_eq_right hpair] using hbase

end Erdos361.A15
