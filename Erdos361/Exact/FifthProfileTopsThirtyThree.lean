module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.UpperBound.Outer.LowBands.Quotient
import all Erdos361.Exact.FifthProfileTopsChecker
import all Erdos361.Certificates.LowBandsDense.Band5Top33Check
import all Erdos361.UpperBound.Outer.LowBands.Band5Through27.Top33
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Outer.LowBands.Strips
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The strict top comparison after projection from order thirty-three -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

/-- Three labels at order eleven suffice when its fibers are at most half full. -/
private theorem fifth_profile_three {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile U S P)
    (hrow : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ 11 ∣ leastPositive (S n) ∧
      (rowResidues (S n) 11 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 3)
    (hhalf : ∀ᶠ n in U, ∀ q : ZMod 11,
      2 * (windowFiber (S n) (leastPositive (S n)) 11 ⌊(4 / 21 : ℝ) * n⌋₊ q).card ≤
        leastPositive (S n) / 11) :
    P (4 / 21) < 1 / 42 := by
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
  · refine (profile_le_of_sparse (m := 2) hP ht (by norm_num : 0 < 11) ?_).trans_lt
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
  refine (profile_le_of_halfStrips hP ht hZ (by simp [hthree]) ?_).trans_lt ?_
  · exact (hrow.and (hA.and hhalf)).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩
  · norm_num [hthree]

private theorem fifth_profile_top_33_cap {A : Finset (ZMod 33)} {μ : ZMod 33 → ℝ}
    (hA : Support 33 5 A) (hmiss : ¬ WordSum A 5 (3 : ZMod 33))
    (hrows : PackingRows 33 A 3 (4 / 21) μ) (hz : μ 0 < 4 / 21) :
    (∑ r, μ r < 33 * (1 / 42)) ∨
      (A.image (ZMod.cast : ZMod 33 → ZMod 11)).card ≤ 3 := by
  classical
  have hok := Band5Top33.supportOK_of_check (by decide) hA hmiss Band5Top33.check33_3
  rw [Band5Top33.supportOK, Bool.or_eq_true] at hok
  rcases hok with hbox | hrest
  · left
    have hbound := Nat.ble_eq.mp hbox
    have hlen := labelList_length hA.zero_mem
    have hn : 8 * A.card < 33 := by simp only [List.length_reverse] at hbound; omega
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun r _ hr => hrows.zero_of_notMem r hr)]
    have := Finset.sum_le_sum (s := A) (fun r _ => hrows.le r)
    simp only [Finset.sum_const, nsmul_eq_mul] at this
    have hnR : 8 * (A.card : ℝ) < 33 := by exact_mod_cast hn
    linarith
  · simp only [Bool.or_eq_true] at hrest
    rcases hrest with (hp | hperiodic) | he
    · exact Or.inl (fifth_profile_top_matching (b := 3) (by decide) hA.zero_mem hrows hz hp)
    · rw [aperiodic_reach hA] at hperiodic
      contradiction
    · simp only [Band5Top33.projectionOK, Bool.and_eq_true] at he
      exact Or.inr ((Band5Top33.card_projection_le hA.zero_mem).trans (Nat.ble_eq.mp he.2))

/-- The only unresolved supports at order thirty-three project to at most
three labels at order eleven. A missing double then saves a half strip. -/
theorem fifth_profile_top_33 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (hrow : ∀ᶠ n in U, 33 ∣ leastPositive (S n) ∧ ¬ 33 ∣ n ∧
      Support 33 5 (rowResidues (S n) 33 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 33 ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod 33))
    (hhalf : ∀ᶠ n in U, 11 ∣ leastPositive (S n) → ¬ 11 ∣ n → ∀ q : ZMod 11,
      2 * (windowFiber (S n) (leastPositive (S n)) 11 ⌊(4 / 21 : ℝ) * n⌋₊ q).card ≤
        leastPositive (S n) / 11)
    {A : Finset (ZMod 33)} (hA : ∀ᶠ n in U, rowResidues (S n) 33 ⌊(4 / 21 : ℝ) * n⌋₊ = A)
    {μ lam : ZMod 33 → ℝ} (hL : LabelProfile U S (4 / 21) 33 μ lam)
    (σ : ZMod 33 ≃+ ZMod 33) (hS : Support 33 5 (A.image σ))
    (hmiss : ¬ WordSum (A.image σ) 5 (3 : ZMod 33))
    (hrows : PackingRows 33 (A.image σ) 3 (4 / 21) (fun r => μ (σ.symm r)))
    (hz : μ (σ.symm 0) < 4 / 21) : P (4 / 21) < 1 / 42 := by
  have hdiv : 11 ∣ 33 := by decide
  have h3420 : 3 ∣ 420 := by decide
  rcases fifth_profile_top_33_cap hS hmiss hrows hz with hmass | hproj
  · rw [show ∑ r, μ (σ.symm r) = ∑ r, μ r from Equiv.sum_comp σ.symm.toEquiv μ,
      sum_labelMass hP.toIsProfile hL] at hmass
    norm_num at hmass
    linarith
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
  exact fifth_profile_three hP.toIsProfile (hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (hfib.mono fun _ h => h.2.2.2)

end Erdos361.Reciprocal
