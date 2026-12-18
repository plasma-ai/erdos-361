module

public import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.Certificates.LowBandsDense.Band5Top33Check
import Erdos361.UpperBound.Outer.LowBands.Band5PhaseMass
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Outer.LowBands.Strips
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The band-five top profile at order 33 -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

private theorem band5_order11_absent_double_pair :
    ∀ i j : ZMod 11, i ≠ 0 → j ≠ 0 → i ≠ j →
      i + i ∉ [0, i, j] ∨ j + j ∉ [0, i, j] := by
  decide +kernel

/-- Three labels at order eleven suffice when its fibers are at most half full. -/
private theorem band5_order11_card_le_three {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile U S P)
    (hrow : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n) ∧
      (rowResidues (S n) 11 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 3)
    (hhalf : ∀ᶠ n in U, ∀ q : ZMod 11,
      2 * (windowFiber (S n) (leastPositive (S n)) 11 ⌊(4 / 21 : ℝ) * n⌋₊ q).card ≤
        leastPositive (S n) / 11) :
    P (4 / 21) ≤ 1 / 42 := by
  classical
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 11 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨n, ⟨-, -, hcardn⟩, hAn⟩ := (hrow.and hA).exists
  have h0 : 0 ∈ A := by
    rw [← hAn]
    exact zero_mem_rowResidues _ _ _
  have hcard : A.card ≤ 3 := hAn ▸ hcardn
  by_cases hsmall : A.card ≤ 2
  · refine (profile_le_of_sparse (m := 2) hP ht (by norm_num : 0 < 11) ?_).trans
      (by norm_num)
    exact (hrow.and (hA.and hhalf)).mono fun _ h =>
      ⟨h.1.1, h.1.2.1, h.2.1.symm ▸ hsmall, h.2.2⟩
  have hthree : A.card = 3 := by omega
  have hAE : (A.erase 0).card = 2 := by have := Finset.card_erase_add_one h0; omega
  obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hAE
  have hi0 := Finset.ne_of_mem_erase (show i ∈ A.erase 0 by simp [hpair])
  have hj0 := Finset.ne_of_mem_erase (show j ∈ A.erase 0 by simp [hpair])
  have heq : A = {0, i, j} := by rw [← Finset.insert_erase h0, hpair]
  obtain ⟨c, hc, habs⟩ : ∃ c ∈ A, c + c ∉ A := by
    rcases band5_order11_absent_double_pair i j hi0 hj0 hij with h | h
    · exact ⟨i, by simp [heq], by simpa [heq] using h⟩
    · exact ⟨j, by simp [heq], by simpa [heq] using h⟩
  have hZ : ∀ z ∈ ({c} : Finset (ZMod 11)), z ∈ A ∧ z + z ∉ A := by
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact ⟨hc, habs⟩
  refine (profile_le_of_halfStrips hP ht hZ (by simp [hthree]) ?_).trans ?_
  · exact (hrow.and (hA.and hhalf)).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩
  · norm_num [hthree]

/-- Undoing the unit normalization does not introduce projected labels. -/
private theorem band5_card_projection_le_of_image (A : Finset (ZMod 33))
    (σ : ZMod 33 ≃+ ZMod 33) :
    (A.image (ZMod.cast : ZMod 33 → ZMod 11)).card ≤
      ((A.image σ).image (ZMod.cast : ZMod 33 → ZMod 11)).card := by
  classical
  let π : ZMod 33 → ZMod 11 := ZMod.cast
  let f (q : ZMod 11) := π (σ.symm (q.val : ZMod 33))
  have hdiv : 11 ∣ 33 := by decide
  have hf (y : ZMod 33) : f (π y) = π (σ.symm y) := by
    change ZMod.cast (σ.symm ((π y).val : ZMod 33)) = (ZMod.cast (σ.symm y) : ZMod 11)
    apply (band5_cast_addEquiv_eq_iff hdiv σ.symm).2
    rw [ZMod.cast_natCast hdiv, ZMod.natCast_zmod_val]
  have hImage : (((A.image σ).image π).image f) = A.image π := by
    simp only [Finset.image_image]
    exact Finset.image_congr fun y _ => by
      change f (π (σ y)) = π y
      rw [hf, AddEquiv.symm_apply_apply]
  change (A.image π).card ≤ ((A.image σ).image π).card
  rw [← hImage]
  exact Finset.card_image_le

private theorem band5_top33_target : ∀ b : Fin 33, b.val ∣ 33 → 3 ∣ b.val → b.val = 3 := by
  decide +kernel

/-- A missing order-33 top quotient forces the join bound when order eleven is half full. -/
theorem band5_top33_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21) (hn : ∀ᶠ n in U, 420 ∣ n)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (hrow : ∀ᶠ n in U, 33 ∣ leastPositive (S n) ∧ ¬ 33 ∣ n ∧
      Support 33 5 (rowResidues (S n) 33 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 33 ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod 33))
    (hhalf : ∀ᶠ n in U, 11 ∣ leastPositive (S n) → ¬ 11 ∣ n → ∀ q : ZMod 11,
      2 * (windowFiber (S n) (leastPositive (S n)) 11 ⌊(4 / 21 : ℝ) * n⌋₊ q).card ≤
        leastPositive (S n) / 11) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  have hdiv : 11 ∣ 33 := by decide
  have h3420 : 3 ∣ 420 := by decide
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 33 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 33
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 33
  obtain ⟨n, hn420, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hn.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hmiss
  have hrows := packingRows_of_profile hP (by decide : 0 < (33 : ℕ)) ht ha
    (hrow.mono fun _ h => h.1) hL hA (hb.mono fun _ h => h.trans hbn.symm)
  obtain ⟨σ, c, hcd, hcl, hgc, hσ⟩ := exists_divisor_target hdn
  have hc : c = 3 := band5_top33_target ⟨c, hcl⟩ hcd (hgc 3 (by decide) (h3420.trans hn420))
  subst c
  have hσ₃ : σ (n : ZMod 33) = (3 : ZMod 33) := by
    simpa only [Nat.cast_ofNat] using hσ
  rcases Band5Top33.cap_or_projection (hS.image σ)
      (by rwa [← hσ₃, wordSum_image_iff]) (hσ ▸ hrows.image σ) with hmass | hproj
  · rw [show ∑ r, μ (σ.symm r) = ∑ r, μ r from Equiv.sum_comp σ.symm.toEquiv μ,
      sum_labelMass hP.toIsProfile hL] at hmass
    exact le_of_mul_le_mul_left hmass (by positivity)
  have hcard := (band5_card_projection_le_of_image A σ).trans hproj
  have hfib : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n) ∧
      (rowResidues (S n) 11 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 3 ∧ ∀ q : ZMod 11,
      2 * (windowFiber (S n) (leastPositive (S n)) 11 ⌊(4 / 21 : ℝ) * n⌋₊ q).card ≤
        leastPositive (S n) / 11 := by
    filter_upwards [hx, hn, hrow, hA, hhalf] with m hxm hm420 hrowm hAm hhalfm
    have hx11 := hdiv.trans hrowm.1
    have hm11 : ¬ 11 ∣ m := fun hm11 => hrowm.2.1
      ((by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd (h3420.trans hm420) hm11)
    refine ⟨hxm, hx11, ?_, hhalfm hx11 hm11⟩
    rw [← image_cast_rowResidues hdiv, hAm]
    exact hcard
  exact band5_order11_card_le_three hP.toIsProfile (hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (hfib.mono fun _ h => h.2.2.2)

end Erdos361
