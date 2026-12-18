module

public import Erdos361.Exact.FifthProfileTopsTwo
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.Exact.FifthProfileTopsChecker
import Erdos361.Exact.FifthProfileTopsFull
import Erdos361.Exact.FifthProfileTopsThirtyThree
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Shared.Triples
import all Erdos361.UpperBound.Outer.LowBands.Band5Top
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Equality in the bounded fivefold quotient at the fifth join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {d : ℕ}

/-- A sparse small quotient can tie only at order eight.
For larger quotients the rank bound excludes a full zero class.
A deficit in that class makes the matching bound strict. -/
theorem fifth_profile_tops (D : FifthProfileData U S P a s) (hg : FifthGcd U S (4 / 21))
    (ha : a ≤ 5 / 42)
    (hhalf : ∀ q : ℕ, 0 < q → q < 28 → ∀ᶠ n : ℕ in U, q ∣ leastPositive (S n) → ¬ q ∣ n →
      ∀ r : ZMod q, 2 * (windowFiber (S n) (leastPositive (S n)) q ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / q)
    (hd0 : 0 < d) (hd52 : d < 52)
    (hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d)) :
    FifthProfileTwo U S := by
  rcases lt_or_ge d 28 with hd | hd28
  · by_cases he : d = 8
    · refine fifth_profile_tops_two hg (Or.inl he) (hrow.mono fun n h => ⟨h.1, h.2.1, ?_⟩)
      have := h.2.2.1.card
      omega
    obtain ⟨n, hn420, -, hdn, -⟩ := (D.hd.and hrow).exists
    have hd420 : ¬ d ∣ 420 := fun h => hdn (h.trans hn420)
    have hsmall : ∀ j ∈ List.range 28, 0 < j → ¬ j ∣ 420 → j ≠ 8 →
        4 * ((j + 3) / 5) < j := by decide +kernel
    have hm := hsmall d (List.mem_range.mpr hd) hd0 hd420 he
    have hmR : 4 * (((d + 3) / 5 : ℕ) : ℝ) < d := by exact_mod_cast hm
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    exfalso
    apply D.hj.not_gt
    refine (profile_le_of_sparse (m := (d + 3) / 5) D.hP.toIsProfile
      (by norm_num) hd0 ?_).trans_lt ?_
    · filter_upwards [D.hx, hrow, hhalf d hd0 hd] with n hxn ⟨hdx, hdn, hS, _⟩ hfib
      exact ⟨hxn, hdx, by have := hS.card; omega, hfib hdx hdn⟩
    · rw [div_lt_iff₀ (by positivity)]
      linarith only [hmR]
  exfalso
  have hP := D.hP
  have hn₀ := D.hd
  have hx := D.hx
  let : NeZero d := ⟨hd0.ne'⟩
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht d
  obtain ⟨n, hn, ⟨-, hdn, hS, hmiss⟩, hAn, hbn⟩ := (hn₀.and (hrow.and (hA.and hb))).exists
  rw [hAn] at hS hmiss
  have hb' : ∀ᶠ m : ℕ in U, (m : ZMod d) = (n : ZMod d) := hb.mono fun _ h => h.trans hbn.symm
  have hrows := packingRows_of_profile hP hd0 ht (ha.trans (by norm_num)) (hrow.mono fun _ h => h.1) hL hA hb'
  obtain ⟨σ, hσ, hlt⟩ := exists_gcd_target hdn
  have hgcd : Nat.gcd d 420 ∣ Nat.gcd n d := Nat.dvd_gcd
    ((Nat.gcd_dvd_right d 420).trans hn) (Nat.gcd_dvd_left d 420)
  have hz : μ (σ.symm 0) < 4 / 21 := by
    rw [map_zero]
    by_contra! hm
    have hle := labelMass_le_width hd0 hP ht hL 0
    have ha₀ : a = 0 := by
      have := D.ha
      rcases le_max_iff.mp hle with h | h <;> linarith
    have heq : μ 0 = 4 / 21 := by
      rw [ha₀, sub_zero, max_eq_right ht] at hle
      exact hle.antisymm hm
    have hx' := hrow.mono fun _ h => h.1
    have htail : LabelTail U S d 0 0 := by
      intro ε hε
      have h := zero_labelTail hP hd0 ht (ha.trans (by norm_num)) hx' hL
        (by linarith) (show 0 < ε / 2 by linarith)
      simpa [heq, add_halves] using h (ε / 2) (by linarith)
    apply fifth_profile_tops_full D ha₀ (by omega : 16 ≤ d) (by omega) hx' htail
    intro q hq hqd hlt hm c _
    have hq' : q < 28 := by
      have := Nat.le_of_dvd (show 0 < d - q by omega) (Nat.dvd_sub hqd (dvd_refl q))
      omega
    filter_upwards [hhalf q hq hq', hx', hm] with m hf hxm hqm
    exact hf (hqd.trans hxm) hqm c
  by_cases hd33 : d = 33
  · subst d
    have h3 : n.gcd 33 = 3 := by
      have hcheck : ∀ c : Fin 33, c.val ∣ 33 → 3 ∣ c.val → c.val = 3 := by decide +kernel
      exact hcheck ⟨n.gcd 33, hlt⟩ (Nat.gcd_dvd_right _ _) hgcd
    have hσ' : σ (n : ZMod 33) = 3 := by rw [hσ, h3, Nat.cast_ofNat]
    apply D.hj.not_gt
    exact fifth_profile_top_33 hP hn₀ hx hrow (hhalf 11 (by decide) (by decide)) hA hL σ
      (hS.image σ) (by rw [← hσ', wordSum_image_iff]; exact hmiss) (hσ' ▸ hrows.image σ) hz
  rcases fifth_profile_tops_checker hd28 hd33 hd52 (Nat.gcd_dvd_right n d) hlt hgcd (hS.image σ)
      (by rwa [← hσ, wordSum_image_iff]) (hσ ▸ hrows.image σ) hz with hsum | ⟨rfl, hgcd4, hcard⟩
  · rw [show ∑ r, μ (σ.symm r) = ∑ r, μ r from Equiv.sum_comp σ.symm.toEquiv μ,
      sum_labelMass hP.toIsProfile hL] at hsum
    exact (not_le_of_gt hsum) (mul_le_mul_of_nonneg_left D.hj (Nat.cast_nonneg d))
  · have hdiv : 22 ∣ 44 := by norm_num
    have h22n : ¬ 22 ∣ n := by
      intro hn22
      have := Nat.dvd_gcd hn22 hdiv
      rw [hgcd4] at this
      norm_num at this
    have hcardA : (A.image (ZMod.cast : ZMod 44 → ZMod 22)).card ≤ 5 := by
      rwa [card_cast_image_eq_card_double_image A σ]
    apply D.hj.not_gt
    refine (profile_le_of_sparse (d := 22) (m := 5) hP.toIsProfile ht (by norm_num) ?_).trans_lt
      (by norm_num)
    filter_upwards [hx, hrow, hA, hb', hhalf 22 (by decide) (by decide)] with m hxm hrowm hAm hbm hhalfm
    have hdvd := hdiv.trans hrowm.1
    have h22m : ¬ 22 ∣ m := by
      simpa only [← ZMod.natCast_eq_zero_iff, ← ZMod.cast_natCast hdiv, hbm] using h22n
    refine ⟨hxm, hdvd, ?_, hhalfm hdvd h22m⟩
    rw [← image_cast_rowResidues hdiv, hAm]
    exact hcardA

end Erdos361.Reciprocal
