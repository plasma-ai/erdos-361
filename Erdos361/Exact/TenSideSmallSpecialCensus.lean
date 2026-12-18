module

public import Erdos361.Exact.TenSideSmallData
public import Erdos361.UpperBound.Rows.Row26.GateSpecialOrders
import all Erdos361.UpperBound.Rows.Row26.GateSpecial
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict special census on the order-thirteen ramp

The census prices the zero class at the cutoff seven twenty-thirds.
The actual cutoff saves the whole intervening length on that class,
including when a word pays for some of the nonzero labels.
-/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.Reciprocal

open Shared T6 A15 Row26 Certificates.Row26Doubled

/-- The moving benchmark plus the unused length of the zero class
strictly exceeds the census allowance even at the left endpoint. -/
private theorem ten_side_small_special_excess {e : ℕ} {s : ℝ}
    (he : 4 ≤ e) (hs : 133 / 440 ≤ s) :
    (e : ℝ) * capUnits < unitScale * (e * Row26.bound s + (7 / 23 - s)) := by
  rw [capUnits_cast, mul_left_comm]
  apply mul_lt_mul_of_pos_left _ unitScale_pos
  have he' : (4 : ℝ) ≤ e := by exact_mod_cast he
  unfold Row26.bound
  nlinarith only [hs, mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hs)]

/-- At a checked target, neither a budget leaf, a loss word nor a
reflected support can attain equality on the ramp. -/
theorem ten_side_small_special_census {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e u b : ℕ} [NeZero e] (D : TenSideSmallData U S P a s)
    (ha : 133 / 5720 ≤ a) (hs : s ≤ 7 / 23) (he₄ : 4 ≤ e) (he : e ≤ 19)
    (hu : IsUnit (u : ZMod e)) (T : Finset (ZMod e))
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : (b : ZMod e) ∉ T + T)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) t (1 / 2 - a))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hcheck : checkSpecialWith e b (specialLeaf specialWords specialReflected e b) = true)
    (hrefl : ReflectedCapOn e (133 / 440) (fun s => Row26.bound s - 1 / 100000)) : False := by
  classical
  have has : a ≤ s := by
    by_contra! h
    have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale s h.le
    linarith only [D.hl, D.hm, hz]
  have hs₀ : 0 ≤ s := by linarith only [D.hl]
  have hH : 0 ≤ 1 / 2 - a := by linarith only [has, hs]
  have hbudget : (2993 / 5720 : ℝ) ≤ 1 - (1 / 2 - a) := by linarith only [ha]
  obtain ⟨E, hE, ⟨M⟩⟩ := exists_massData D.hP hs₀ (NeZero.pos e) hu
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
      have h := first_word_ge_of_tail M D.hP hu hH (htail _ (hL htl)) hb (fun _ : Fin 1 => r)
        (fun _ => hr) hw
      simp only [Fin.sum_univ_one] at h
      linarith only [h, hbudget, (M.height_mem r hr).2, hs]
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨ht.1, by omega⟩, by simp [hh]⟩
  let A := (allowedLabels e b L).filter fun r => decide (r ∈ E)
  have hA {r : ℕ} : r ∈ A ↔ r ∈ E :=
    List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hAllowed h, decide_eq_true h⟩⟩
  have hAnd : A.Nodup := ((List.nodup_range' (step := 1)).filter _).filter _
  have hAset : A.toFinset = E := Finset.ext fun r => List.mem_toFinset.trans hA
  have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL ht)
  have hwidth (r : ℕ) (hr : r ∈ E) : (unitScale : ℝ) * M.mass r ≤ (labelWidth e b L A r : ℝ) :=
    mass_le_labelWidth M D.hP hu hH ha hs₀ hs he₄ he hbudget hLf
      hb (fun z hz => hA.mp hz) hr
  have hmass : (unitScale : ℝ) * ∑ r ∈ E, M.mass r ≤ ((A.map (labelWidth e b L A)).sum : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_list_sum, List.map_map, ← List.sum_toFinset _ hAnd, hAset]
    exact Finset.sum_le_sum hwidth
  have hzero : 0 ∉ E := fun h => (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  have hz : (unitScale : ℝ) * (M.mass 0 + (7 / 23 - s)) ≤ cutoffUnits - minimumUnits := by
    have hm := M.zero_mass
    rw [min_eq_left has] at hm
    rw [cutoffUnits_cast, minimumUnits_cast, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm, ha]) unitScale_pos.le
  have hstrict : (e : ℝ) * capUnits <
      unitScale * (M.mass 0 + (7 / 23 - s)) + unitScale * ∑ r ∈ E, M.mass r := by
    have h := ten_side_small_special_excess he₄ D.hl
    rw [show Row26.bound s = P s from D.hm.symm, M.total, Finset.sum_insert hzero] at h
    linarith only [h]
  have hmC : minimumUnits ≤ cutoffUnits := by decide +kernel
  rcases special_budget_or_leaf (T := L) (E := A) hcheck List.filter_sublist hvalid
    List.filter_sublist with hnum | hleaf
  · have hnum' := (Nat.cast_le (α := ℝ)).mpr hnum
    rw [widthTotal, Nat.cast_add, Nat.cast_sub hmC, Nat.cast_mul] at hnum'
    linarith only [hstrict, hz, hmass, hnum']
  rcases specialLeaf_cases hleaf with ⟨word, hloss⟩ | hr
  · have hloss' := mass_sum_le_of_loss M D.hP hu hH hs hbudget hLf hb hAnd hAset hwidth hloss
    simp only [lossValid, Bool.and_eq_true, decide_eq_true_eq] at hloss
    have hnum' := (Nat.cast_le (α := ℝ)).mpr hloss.2
    rw [Nat.cast_add, Nat.cast_add, widthTotal, Nat.cast_add, Nat.cast_sub hmC, Nat.cast_mul]
      at hnum'
    linarith only [hstrict, hz, hloss', hnum']
  have href := hrefl U S P a s (1 / 2 - a) u b E M D.hP hu hH ha has D.hl hs hbudget
    L A hr hLf hAset hb
  unfold Row26.bound at href
  linarith only [href, D.hm]

end Erdos361.Reciprocal
