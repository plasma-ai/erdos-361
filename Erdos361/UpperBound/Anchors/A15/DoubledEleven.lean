module

public import Erdos361.UpperBound.Anchors.A15.DoubledElevenReflection
public import Erdos361.UpperBound.Anchors.A15.DoubledNine
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Order eleven in the exceptional doubled gate -/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.A15

open Shared T6

/-- Supports at order eleven with a separate additive charge. -/
def elevenDoubledRepair (T E : List ℕ) : Bool :=
  ((T == [0, 4, 5, 9, 10]) && ((E == [5, 6, 10]) || (E == [4, 5, 6, 10]))) ||
    ((T == [0, 7, 8, 9, 10]) && ((E == [8, 9, 10]) || (E == [7, 8, 9, 10])))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem checked_eleven_doubled :
    checkExceptionalDoubledTargetWith 11 1 elevenDoubledRepair = true := by
  decide +kernel

private theorem eleven_repair_cases {T E : List ℕ} (h : elevenDoubledRepair T E = true) :
    (T = [0, 4, 5, 9, 10] ∧ E = [5, 6, 10]) ∨ (T = [0, 4, 5, 9, 10] ∧ E = [4, 5, 6, 10]) ∨
    (T = [0, 7, 8, 9, 10] ∧ E = [8, 9, 10]) ∨ (T = [0, 7, 8, 9, 10] ∧ E = [7, 8, 9, 10]) := by
  simp only [elevenDoubledRepair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hT, hE | hE⟩ | ⟨hT, hE | hE⟩
  · exact Or.inl ⟨hT, hE⟩
  · exact Or.inr (Or.inl ⟨hT, hE⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hT, hE⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hT, hE⟩))

private theorem eleven_word_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {u k t : ℕ} {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) 11 u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod 11)) (hH : 0 ≤ H) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (htail : ProfileTail U S (u : ZMod 11) (t : ZMod 11) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1)
    (w : Fin k → ℕ) (hw : ∀ i, w i ∈ E) (hmod : ((∑ i, w i) + t) % 11 = 1) :
    ∑ i, D.mass (w i) ≤ (k : ℝ) * (921 / 3080) - 527 / 1000 := by
  have hres : (∑ i, (w i : ZMod 11)) + (t : ZMod 11) = (1 : ZMod 11) := by
    rw [← Nat.cast_sum]
    simpa only [Nat.cast_one] using (exceptional_cast_sum_hits hmod :
      ((∑ i, w i : ℕ) : ZMod 11) + (t : ZMod 11) = ((1 : ℕ) : ZMod 11))
  have hwidth := word_width_le_of_tail D hP hu hH htail hb w hw hres
  linarith only [hwidth, hbudget]

/-- The order-eleven cap at normalized target 1, including all four repair rows. -/
theorem profile_le_of_normalized_eleven_doubled_tail {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a H : ℝ} {u : ℕ} {E : Finset ℕ}
    (D : DenseMassData U S P a (921 / 3080) 11 u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod 11)) (hE : E ⊆ Finset.Ioo 0 11) (hH : 0 ≤ H)
    (ha : 27 / 1000 ≤ a) (hbudget : (527 / 1000 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod 11)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = 11) (hmiss : 1 ∉ T + T)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod 11) t H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1) : P (921 / 3080) ≤ 3 / 56 := by
  classical
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = ((1 : ℕ) : ZMod 11) := by
    simpa only [Nat.cast_one] using hb
  refine profile_le_of_exceptional_doubled_tail_cases (b := 1) D hP hu (by decide) (by decide) hE
    hH ha hbudget T hT₀ hT (by simpa only [Nat.cast_one] using hmiss) htail hb' ?_
  intro L A hLsub hLvalid hAsub hL hAset
  rcases exceptional_width_budget_or_alternative checked_eleven_doubled hLsub hLvalid hAsub with hnum | hrepair
  · exact Or.inl hnum
  · refine Or.inr ?_
    have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL t ht)
    have hAf (r : ℕ) (hr : r ∈ A) : r ∈ E := by rw [← hAset]; exact List.mem_toFinset.mpr hr
    have hwidth (r : ℕ) (hr : r ∈ A) : (exceptionalWidthScale : ℝ) * D.mass r ≤
        (exceptionalLabelWidth 11 1 L A r : ℝ) :=
      exceptional_mass_le_label_width D hP hu hH ha (by decide) (by decide) hbudget hLf hb' hAf (hAf r hr)
    have hz : D.mass 0 ≤ (921 / 3080 - 27 / 1000 : ℝ) :=
      D.zero_mass.trans (sub_le_sub_left (le_min ha (by norm_num)) _)
    have htotal := D.total.trans (congrArg (fun F : Finset ℕ => ∑ r ∈ insert 0 F, D.mass r) hAset).symm
    rcases eleven_repair_cases hrepair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h5 := hwidth 5 (by decide)
      have h6 := hwidth 6 (by decide)
      rw [show exceptionalLabelWidth 11 1 [0, 4, 5, 9, 10] [5, 6, 10] 5 = 3368379014000 by decide +kernel] at h5
      rw [show exceptionalLabelWidth 11 1 [0, 4, 5, 9, 10] [5, 6, 10] 6 = 636804047880 by decide +kernel] at h6
      have hword := eleven_word_width D hP hu hH hbudget (hLf 9 (by decide)) hb (![5, 10, 10])
        (fun i => by fin_cases i <;> apply hAf <;> decide) (by decide)
      norm_num [exceptionalWidthScale, Fin.sum_univ_three, Finset.sum_insert] at h5 h6 hword htotal ⊢
      linarith only [h5, h6, hword, hz, htotal]
    · have h5 := hwidth 5 (by decide)
      have h6 := hwidth 6 (by decide)
      rw [show exceptionalLabelWidth 11 1 [0, 4, 5, 9, 10] [4, 5, 6, 10] 5 = 3368379014000 by decide +kernel] at h5
      rw [show exceptionalLabelWidth 11 1 [0, 4, 5, 9, 10] [4, 5, 6, 10] 6 = 636804047880 by decide +kernel] at h6
      have hword := eleven_word_width D hP hu hH hbudget (hLf 9 (by decide)) hb (![4, 10])
        (fun i => by fin_cases i <;> apply hAf <;> decide) (by decide)
      norm_num [exceptionalWidthScale, Fin.sum_univ_two, Finset.sum_insert] at h5 h6 hword htotal ⊢
      linarith only [h5, h6, hword, hz, htotal]
    · have hEeq : E = ({8, 9, 10} : Finset ℕ) := by rw [← hAset]; decide
      have D' : DenseMassData U S P a (921 / 3080) 11 u ({8, 9, 10} : Finset ℕ) := hEeq ▸ D
      exact profile_le_of_eleven_reflected_doubled_tail D' hP hu hH ha hbudget
        (by simpa only [Nat.cast_ofNat] using hLf 7 (by decide)) hb
    · have h8 := hwidth 8 (by decide)
      have h10 := hwidth 10 (by decide)
      rw [show exceptionalLabelWidth 11 1 [0, 7, 8, 9, 10] [7, 8, 9, 10] 8 = 636804047880 by decide +kernel] at h8
      rw [show exceptionalLabelWidth 11 1 [0, 7, 8, 9, 10] [7, 8, 9, 10] 10 = 3567545982000 by decide +kernel] at h10
      have hword := eleven_word_width D hP hu hH hbudget (hLf 7 (by decide)) hb (![7, 9])
        (fun i => by fin_cases i <;> apply hAf <;> decide) (by decide)
      norm_num [exceptionalWidthScale, Fin.sum_univ_two, Finset.sum_insert] at h8 h10 hword htotal ⊢
      linarith only [h8, h10, hword, hz, htotal]

/-- The physical exceptional cap at order eleven for every nonzero target. -/
theorem profile_le_of_eleven_doubled_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 27 / 1000 ≤ a)
    (T : Finset (ZMod 11)) (b : ZMod 11) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = 11) (hmiss : b ∉ T + T)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod 11) r (1 / 2 - a)) : P (921 / 3080) ≤ 3 / 56 := by
  by_cases ha' : a ≤ (921 / 3080 : ℝ)
  · classical
    have hb₀ : b ≠ 0 := by
      intro hz
      exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hbunit : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
    let u : ℕ := (b⁻¹).val
    have huval : (u : ZMod 11) = b⁻¹ := ZMod.natCast_zmod_val _
    have hu : IsUnit (u : ZMod 11) := by rw [huval]; exact hbunit.inv
    have hub : (u : ZMod 11) * b = 1 := by rw [huval, ZMod.inv_mul_of_unit _ hbunit]
    let L := T.image (fun r => (u : ZMod 11) * r)
    have hL₀ : 0 ∈ L := Finset.mem_image.mpr ⟨0, hT₀, mul_zero _⟩
    have hL : 2 * L.card + 1 = 11 := by
      rw [show L.card = T.card from Finset.card_image_of_injective _ (fun _ _ h => hu.mul_left_cancel h), hT]
    have hmiss' : 1 ∉ L + L := by
      intro ht
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      apply hmiss
      refine Finset.mem_add.mpr ⟨r, hr, s, hs, hu.mul_left_cancel ?_⟩
      rwa [mul_add, hub]
    have htail' (r : ZMod 11) (hr : r ∈ L) : ProfileTail U S (u : ZMod 11) r (1 / 2 - a) := by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      intro ε hε
      filter_upwards [htail t ht ε hε] with n hn z hz hheight
      exact hn z (by simpa only [one_mul] using hu.mul_left_cancel hz) hheight
    have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 11) * (n : ZMod 11) = 1 := hb.mono fun _ hn => by rw [hn, hub]
    obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 921 / 3080) (by decide : 0 < 11) hu
    exact profile_le_of_normalized_eleven_doubled_tail (H := 1 / 2 - a) D hP hu hE
      (by linarith only [ha']) ha (by linarith only [ha]) L hL₀ hL hmiss' htail' hb'
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge ha')]
    norm_num

end Erdos361.A15
