module

public import Erdos361.UpperBound.Anchors.A15.DoubledNine
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Normalizing the target in exceptional prime quotients -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.A15

open Shared T6

/-- The physical prefix cap in an exceptional prime quotient with normalized target 1. -/
def NormalizedPrimeDoubledTailCap (e : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a H : ℝ)
    (u : ℕ) (E : Finset ℕ), DenseMassData U S P a (921 / 3080) e u E → StandingProfile U S P a →
    IsUnit (u : ZMod e) → E ⊆ Finset.Ioo 0 e → 0 ≤ H → 27 / 1000 ≤ a → (527 / 1000 : ℝ) ≤ 1 - H →
    ∀ T : Finset (ZMod e), 0 ∈ T → 2 * T.card + 1 = e → 1 ∉ T + T →
      (∀ t ∈ T, ProfileTail U S (u : ZMod e) t H) →
      (∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = 1) → P (921 / 3080) ≤ 3 / 56

/-- Any nonzero target in a prime quotient can be normalized to 1 without
changing the physical tail height or the number of occupied tail labels. -/
theorem profile_le_of_prime_doubled_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} (he : Nat.Prime e) (hcap : NormalizedPrimeDoubledTailCap e)
    (hP : StandingProfile U S P a) (ha : 27 / 1000 ≤ a)
    (T : Finset (ZMod e)) (b : ZMod e) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : b ∉ T + T)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) : P (921 / 3080) ≤ 3 / 56 := by
  by_cases ha' : a ≤ (921 / 3080 : ℝ)
  · classical
    have hb₀ : b ≠ 0 := by
      intro hz
      exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
    let : Fact (Nat.Prime e) := ⟨he⟩
    have hbunit : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
    let u : ℕ := (b⁻¹).val
    have huval : (u : ZMod e) = b⁻¹ := ZMod.natCast_zmod_val _
    have hu : IsUnit (u : ZMod e) := by rw [huval]; exact hbunit.inv
    have hub : (u : ZMod e) * b = 1 := by rw [huval, ZMod.inv_mul_of_unit _ hbunit]
    let L := T.image (fun r => (u : ZMod e) * r)
    have hL₀ : 0 ∈ L := Finset.mem_image.mpr ⟨0, hT₀, mul_zero _⟩
    have hL : 2 * L.card + 1 = e := by
      rw [show L.card = T.card from Finset.card_image_of_injective _ (fun _ _ h => hu.mul_left_cancel h), hT]
    have hmiss' : 1 ∉ L + L := by
      intro ht
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      apply hmiss
      refine Finset.mem_add.mpr ⟨r, hr, s, hs, hu.mul_left_cancel ?_⟩
      rwa [mul_add, hub]
    have htail' (r : ZMod e) (hr : r ∈ L) : ProfileTail U S (u : ZMod e) r (1 / 2 - a) := by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      intro ε hε
      filter_upwards [htail t ht ε hε] with n hn z hz hheight
      exact hn z (by simpa only [one_mul] using hu.mul_left_cancel hz) hheight
    have hb' : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = 1 := hb.mono fun _ hn => by rw [hn, hub]
    obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 921 / 3080) he.pos hu
    exact hcap U S P a (1 / 2 - a) u E D hP hu hE (by linarith only [ha']) ha
      (by linarith only [ha]) L hL₀ hL hmiss' htail' hb'
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge ha')]
    norm_num

/-- A direct exceptional census certifies the normalized prime case. -/
theorem normalizedPrimeDoubledTailCap_of_check {e : ℕ} (he₄ : 4 ≤ e) (he : e ≤ 19)
    (hcheck : checkExceptionalDoubledTarget e 1 = true) : NormalizedPrimeDoubledTailCap e := by
  intro U S P a H u E D hP hu hE hH ha hbudget T hT₀ hT hmiss htail hb
  have : NeZero e := ⟨by omega⟩
  exact profile_le_of_checked_exceptional_doubled_tail D hP hu he₄ he hE hH ha hbudget T hT₀ hT
    (by simpa only [Nat.cast_one] using hmiss) htail (by simpa only [Nat.cast_one] using hb) hcheck

end Erdos361.A15
