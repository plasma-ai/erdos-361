module

public import Erdos361.UpperBound.Anchors.A15.DoubledExceptionalWidths
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict exceptional doubled bounds at the two plateaus -/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.Reciprocal

open Shared T6 A15

/-- The realized saturated tail and prefix support reduce the physical cap
to an integer width budget or a separately proved support case. -/
theorem two_band_doubled_cases {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a H : ℝ} {e u b : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (he₄ : 4 ≤ e) (he : e ≤ 19) (hE : E ⊆ Finset.Ioo 0 e)
    (hH : 0 ≤ H) (ha : 27 / 1000 < a) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : (b : ZMod e) ∉ T + T)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) t H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hcases : ∀ (L A : List ℕ), L <+ List.range e → exceptionalTailValid e b L = true →
      A <+ exceptionalAllowed e b L → (∀ t ∈ L, (t : ZMod e) ∈ T) → A.toFinset = E →
      exceptionalWidthTotal e b L A ≤ e * exceptionalCapUnits ∨ P (921 / 3080) < 3 / 56) :
    P (921 / 3080) < 3 / 56 := by
  classical
  let L : List ℕ := (List.range e).filter fun t : ℕ => decide ((t : ZMod e) ∈ T)
  have hL {t : ℕ} (ht : t ∈ L) : (t : ZMod e) ∈ T := of_decide_eq_true (List.mem_filter.mp ht).2
  have hval (t : ZMod e) (ht : t ∈ T) : t.val ∈ L := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr t.val_lt, decide_eq_true (by simpa only [ZMod.natCast_zmod_val] using ht)⟩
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
    rw [← List.toFinset_card_of_nodup hLnd, hLset, Finset.card_image_of_injective _ (ZMod.val_injective e)]
  have hLall : L.all (fun r => !exceptionalTailHit e b L r) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    have hh : exceptionalTailHit e b L r = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨t, ht, hmod⟩ := exceptionalTailHit_iff.mp hh
      exact hmiss (Finset.mem_add.mpr ⟨(r : ZMod e), hL hr, (t : ZMod e), hL ht, exceptional_cast_sum_hits hmod⟩)
    simp [hh]
  have hvalid : exceptionalTailValid e b L = true := by
    simp [exceptionalTailValid, hL₀, hLcard, hT, hLall]
  have hAllowed {r : ℕ} (hr : r ∈ E) : r ∈ exceptionalAllowed e b L := by
    have ht := Finset.mem_Ioo.mp (hE hr)
    have hh : exceptionalTailHit e b L r = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨t, htl, hmod⟩ := exceptionalTailHit_iff.mp hh
      have hw : (∑ _ : Fin 1, (r : ZMod e)) + (t : ZMod e) = (b : ZMod e) := by
        simpa only [Fin.sum_univ_one] using (exceptional_cast_sum_hits hmod :
          (r : ZMod e) + (t : ZMod e) = (b : ZMod e))
      have h := first_word_ge_of_tail D hP hu hH (htail _ (hL htl)) hb (fun _ : Fin 1 => r) (fun _ => hr) hw
      simp only [Fin.sum_univ_one] at h
      linarith only [h, hbudget, (D.height_mem r hr).2]
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨ht.1, by omega⟩, by simp [hh]⟩
  let A := (exceptionalAllowed e b L).filter fun r => decide (r ∈ E)
  have hA {r : ℕ} : r ∈ A ↔ r ∈ E := by
    exact List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hAllowed h, decide_eq_true h⟩⟩
  have hAnd : A.Nodup := ((List.nodup_range' (step := 1)).filter _).filter _
  have hAset : A.toFinset = E := Finset.ext fun r => List.mem_toFinset.trans hA
  rcases hcases L A List.filter_sublist hvalid List.filter_sublist (fun _ => hL) hAset with hnum | hbound
  swap
  · exact hbound
  have hnum' : (exceptionalWidthTotal e b L A : ℝ) ≤ (e : ℝ) * exceptionalCapUnits := by exact_mod_cast hnum
  have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL ht)
  have hAf (z : ℕ) (hz : z ∈ A) := hA.mp hz
  have hpacking := Finset.sum_le_sum (s := E) fun r hr =>
    exceptional_mass_le_label_width D hP hu hH ha.le he₄ he hbudget hLf hb hAf hr
  have hsum := List.sum_toFinset (exceptionalLabelWidth e b L A) hAnd
  rw [hAset] at hsum
  rw [← Finset.mul_sum, ← Nat.cast_sum, hsum] at hpacking
  have hscale : 0 < (exceptionalWidthScale : ℝ) := by norm_num [exceptionalWidthScale]
  have hzero : 0 ∉ E := fun h => (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  -- The zero class has strictly less width than its census allowance.
  have hz : (exceptionalWidthScale : ℝ) * D.mass 0 <
      ((exceptionalCutoffUnits - exceptionalMinimumUnits : ℕ) : ℝ) := by
    have hm := D.zero_mass.trans_lt (sub_lt_sub_left
      (lt_min ha (by norm_num : (27 / 1000 : ℝ) < 921 / 3080)) _)
    have hh := mul_lt_mul_of_pos_left hm hscale
    norm_num [exceptionalWidthScale, exceptionalCutoffUnits, exceptionalMinimumUnits] at hh ⊢
    exact hh
  have htotal : (exceptionalWidthScale : ℝ) * ((e : ℝ) * P (921 / 3080)) <
      exceptionalWidthTotal e b L A := by
    rw [D.total, Finset.sum_insert hzero, mul_add, exceptionalWidthTotal, Nat.add_eq, Nat.sub_eq, Nat.cast_add]
    exact add_lt_add_of_lt_of_le hz hpacking
  have hp := htotal.trans_le hnum'
  rw [exceptionalCapUnits_cast, mul_left_comm (e : ℝ) (exceptionalWidthScale : ℝ)] at hp
  exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hp hscale.le) (Nat.cast_nonneg e)

/-- A checked exceptional width census bounds the actual profile. -/
theorem two_band_doubled_checked {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a H : ℝ} {e u b : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (he₄ : 4 ≤ e) (he : e ≤ 19) (hE : E ⊆ Finset.Ioo 0 e)
    (hH : 0 ≤ H) (ha : 27 / 1000 < a) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : (b : ZMod e) ∉ T + T)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) t H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hcheck : checkExceptionalDoubledTarget e b = true) : P (921 / 3080) < 3 / 56 :=
  two_band_doubled_cases D hP hu he₄ he hE hH ha hbudget T hT₀ hT hmiss htail hb
    fun _ _ hL hvalid hA _ _ => Or.inl (exceptional_width_budget_of_check hcheck hL hvalid hA)

/-- Order nine satisfies the physical exceptional cap for every omitted
target in the class of multiples of 420. -/
theorem two_band_doubled_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 27 / 1000 < a)
    (T : Finset (ZMod 9)) (b : ZMod 9) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = 9) (hmiss : b ∉ T + T)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod 9) r (1 / 2 - a)) : P (921 / 3080) < 3 / 56 := by
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
  obtain ⟨n, hcn, hbn⟩ := (hclass.and hb).exists
  have hdiv : 3 ∣ n := (by decide : 3 ∣ 420).trans hcn
  have hn₃ := Nat.mod_eq_zero_of_dvd hdiv
  have hres := congrArg ZMod.val hbn
  rw [ZMod.val_natCast] at hres
  have hbmod : b.val % 3 = 0 := by rw [← hres, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), hn₃]
  have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb₀ ((ZMod.val_eq_zero b).mp h)
  have hblt := b.val_lt
  have hbcase : b.val = 3 ∨ b.val = 6 := by omega
  have hcheck : checkExceptionalDoubledTarget 9 b.val = true := by
    rcases hbcase with hbval | hbval
    · rw [hbval]
      exact checked_exceptional_nine.1
    · rw [hbval]
      exact checked_exceptional_nine.2
  by_cases ha' : a ≤ (921 / 3080 : ℝ)
  · have h1 : IsUnit ((1 : ℕ) : ZMod 9) := by simp
    obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 921 / 3080) (by decide : 0 < 9) h1
    refine two_band_doubled_checked (H := 1 / 2 - a) D hP h1 (by decide) (by decide) hE
      (by linarith only [ha']) ha (by linarith only [ha]) T hT₀ hT ?_ ?_ ?_ hcheck
    · simpa only [ZMod.natCast_zmod_val] using hmiss
    · simpa only [Nat.cast_one] using htail
    · simpa only [Nat.cast_one, one_mul, ZMod.natCast_zmod_val] using hb
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge ha')]
    norm_num

end Erdos361.Reciprocal
