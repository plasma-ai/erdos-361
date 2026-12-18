module

public import Erdos361.Exact.FifthProfileData
import Erdos361.Exact.FifthProfilePrimeCheck
import Erdos361.Exact.FifthProfilePrimeFourEleven
import Erdos361.Exact.FifthProfilePrimeFourThirteen
import Erdos361.Exact.FifthProfilePrimeRows
import Erdos361.Exact.FifthProfilePrimeThree
import Erdos361.Exact.FifthProfilePrimeTwo
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-! # Classification of the two exceptional prime donors on the fifth band -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Certificates.LowBandsDense Certificates.Band5Transport

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Classify the support at the larger of the join and the original cutoff.
Only three labels survive if the original support already has three. -/
private theorem fifth_prime_support {p : ℕ} [NeZero p] {r b : ZMod p}
    {σ : ZMod p ≃+ ZMod p} {C : Finset (ZMod p)}
    (D : FifthProfileData U S P a s) (hp : p = 11 ∨ p = 13)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(4 / 21 : ℝ) * n⌋₊ r).card)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b) (hσ : σ b = 1)
    (hC : ∀ᶠ n in U, rowResidues (S n) p ⌊max (4 / 21 : ℝ) s * n⌋₊ = C)
    (hC0 : 0 ∈ C) (hCpos : ∃ j ∈ C, j ≠ 0)
    (hactual : Actual p (band5Labels C σ) (σ r).val) :
    FifthPrimeSurvivor p (band5Labels C σ) (σ r).val ∧ (band5Labels C σ).length ≤ 3 := by
  let t := max (4 / 21 : ℝ) s
  have ht : 4 / 21 ≤ t := le_max_left _ _
  have hst : s ≤ t := le_max_right _ _
  have ht₀ : 0 ≤ t := by linarith
  have hu : t < 1 / 5 := max_lt (by norm_num) D.hu
  have hP : t - 1 / 6 ≤ P t := by
    rcases le_total s (4 / 21) with h | h
    · rw [show t = 4 / 21 from max_eq_left h]
      linarith [D.hj]
    · rw [show t = s from max_eq_right h]
      exact D.hi
  have hperiod : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) :=
    hfib.mono fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨μ, z, hL, hZ, hz₀⟩ := exists_band5_labelOnsets D.hP ht₀ hC hperiod hCpos
  have hf := eventually_halfFull_mono ht hfib
  have hphys := band5_physical_of_profile hσ D.hP ht₀ hu.le (D.hs.trans hst) le_rfl
    hL hZ hz₀ hC0 hC hb (hf.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)
  have hm := (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg (α := ℝ) p)).trans_eq
    (sum_band5Labels D.hP.toIsProfile hL hC σ).symm
  have hs := fifth_profile_prime_check hp hactual ht hu hphys hm
  refine ⟨hs, ?_⟩
  by_contra! h4
  obtain ⟨hfixed, hhalf, hdouble⟩ := fifth_profile_prime_rows hσ D.hP ht₀ hu.le
    (D.hs.trans hst) hL hZ hz₀ hC hb (hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩) hphys
  rcases hp with rfl | rfl
  · push_cast at hm
    exact fifth_profile_prime_four_eleven hs h4 ht hu hfixed hm hhalf hdouble
  · push_cast at hm
    exact fifth_profile_prime_four_thirteen hs h4 ht hu hfixed hm hhalf hdouble

/-- An exceptional prime donor forces equality with its ramp. The entire
zero class and the interval in the negative target class are present in
the limiting profile at the original cutoff. -/
theorem fifth_profile_prime {p : ℕ} {r : ZMod p} (D : FifthProfileData U S P a s)
    (hp : p = 11 ∨ p = 13)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(4 / 21 : ℝ) * n⌋₊ r).card) :
    FifthProfileShape U S P s := by
  rcases band5_prime_support_cases D.hP D.hs D.hl.le D.hu.le hp hfib with htwo | hwide
  · exact fifth_profile_prime_two D hp hfib htwo.2
  have hpp : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  let : NeZero p := ⟨hpp.ne_zero⟩
  obtain ⟨A, hA⟩ := exists_eventually_eq_of_finite U
    (fun n : ℕ => rowResidues (S n) p ⌊s * n⌋₊)
  obtain ⟨C, hC⟩ := exists_eventually_eq_of_finite U
    (fun n : ℕ => rowResidues (S n) p ⌊max (4 / 21 : ℝ) s * n⌋₊)
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨n, hnA, hnC, hnb, hnf, hnwide⟩ := (hA.and (hC.and (hb.and (hfib.and hwide)))).exists
  have hgeom : 3 ≤ A.card ∧ A ⊆ C ∧ C.card ≤ 4 ∧ r ∈ C ∧ ¬ WordSum C 3 (b - (r + r)) := by
    simpa only [hnA, hnC, hnb] using hnwide
  obtain ⟨hA3, hAC, hC4, hr, hmiss⟩ := hgeom
  have hA0 : 0 ∈ A := hnA ▸ zero_mem_rowResidues _ _ _
  have hApos : ∃ j ∈ A, j ≠ 0 := by
    by_contra! hzero
    have hone : A.card ≤ 1 := Finset.card_le_one_iff.mpr fun hj hk =>
      (hzero _ hj).trans (hzero _ hk).symm
    omega
  obtain ⟨σ, hσ⟩ := exists_band5_target_normalization hpp hnf.2.2.1
  rw [hnb] at hσ
  have hactual := band5Labels_actual hσ (hAC hA0) (hA3.trans (Finset.card_le_card hAC))
    hC4 hr hmiss
  obtain ⟨hsurv, hlen⟩ := fifth_prime_support D hp hfib hb hσ hC (hAC hA0)
    (hApos.imp fun _ h => ⟨hAC h.1, h.2⟩) hactual
  have hCA : A = C := by
    apply Finset.eq_of_subset_of_card_le hAC
    rw [band5Labels, Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective p),
      Finset.card_image_of_injective _ σ.injective] at hlen
    exact hlen.trans hA3
  rw [← hCA] at hsurv hlen
  have hs : 0 ≤ s := by linarith [D.hl]
  have hperiod : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) :=
    hfib.mono fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨μ, z, hL, hZ, hz₀⟩ := exists_band5_labelOnsets D.hP hs hA hperiod hApos
  have hf := eventually_halfFull_mono (t' := max (4 / 21 : ℝ) s) (le_max_left _ _) hfib
  have hphys := band5_physical_of_profile hσ D.hP hs D.hu.le D.hs (le_max_right _ _)
    hL hZ hz₀ hA0 hA hb (hf.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)
  exact fifth_profile_prime_three D (hfib.mono fun _ h => h.2.2.1) hb hσ hL hsurv hlen
    hphys (sum_band5Labels D.hP.toIsProfile hL hA σ)

end Erdos361.Reciprocal
