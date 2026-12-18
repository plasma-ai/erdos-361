module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.Exact.FifthProfilePrimeCheckData
public import Erdos361.UpperBound.Outer.LowBands.Band5PrimeCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three prime labels at the original fifth-band cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.Band5Transport

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At eleven the two nonzero labels cannot match both lower bounds.
A dense zero label loses too much to repeated copies of each label.
Otherwise the donor forces the onset of label nine above one tenth. -/
private theorem fifth_three_eleven {m z : ℕ → ℝ} {r : ℕ}
    (hu : s < 1 / 5) (hr : r = 0 ∨ r = 10)
    (h : Physical 11 [0, 9, 10] r s (max (4 / 21) s) m z)
    (hm : 2 * s - 1 / 10 ≤ m 0 + m 9 + m 10)
    (hi : 11 * (s - 1 / 6) ≤ m 0 + m 9 + m 10) : False := by
  have hb₀ := h.box 0 (by decide)
  have hz₀ := h.onset_nonneg 0 (by decide)
  have hb₉ := h.box 9 (by decide)
  have hb₁₀ := h.box 10 (by decide)
  by_cases hd : s < 2 * m 0
  · have h₁ := h.zero hd (List.replicate 10 10) (by simp [Word]) (by decide)
    have h₂ := h.zero hd (List.replicate 5 9) (by simp [Word]) (by decide)
    norm_num [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h₁ h₂
    linarith only [hm, hi, hb₀, hz₀, hb₉, hb₁₀, h₁, h₂]
  have h₁ : 2 * m 10 ≤ s := by
    by_contra! hlt
    have hrow := h.dense 10 (by decide) (by decide) hlt [10, 10, 10, 10, 9, 9, 9]
      (by simp [Word]) (by decide) (by decide)
    rw [show [10, 10, 10, 10, 9, 9, 9].count 10 = 4 from by decide] at hrow
    norm_num at hrow
    linarith [h.mass_nonneg 9 (by decide)]
  have ht : max (4 / 21 : ℝ) s < 1 / 5 := max_lt (by norm_num) hu
  rcases hr with rfl | rfl
  · have h₂ := h.shifted (List.replicate 5 9) (by simp [Word]) (by decide)
    norm_num [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h₂
    linarith
  · have h₂ := h.shifted (List.replicate 4 9) (by simp [Word]) (by decide)
    norm_num [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h₂
    linarith

/-- At thirteen the missing label ten forces density at zero.
The two repeated-label inequalities must then both be equalities. -/
private theorem fifth_three_thirteen {m z : ℕ → ℝ} {r : ℕ}
    (hl : 1 / 6 < s) (h : Physical 13 [0, 11, 12] r s (max (4 / 21) s) m z)
    (hm : 3 * s - 1 / 4 ≤ m 0 + m 11 + m 12) :
    m 0 + m 11 + m 12 = 3 * s - 1 / 4 ∧ m 0 = s ∧ m 12 = s - 1 / 12 ∧ 1 / 12 ≤ z 12 := by
  have hb₀ := h.box 0 (by decide)
  have hz₀ := h.onset_nonneg 0 (by decide)
  have hb₁₁ := h.box 11 (by decide)
  have hb₁₂ := h.box 12 (by decide)
  have hout := h.closure [11, 12] (by simp [Word])
  norm_num [label] at hout
  have hd : s < 2 * m 0 := by linarith
  have h₁ := h.zero hd (List.replicate 12 12) (by simp [Word]) (by decide)
  have h₂ := h.zero hd (List.replicate 6 11) (by simp [Word]) (by decide)
  norm_num [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h₁ h₂
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- For a surviving support of size three the maximizing class at thirteen
is the negative of the target. -/
theorem fifth_profile_prime_three {p r : ℕ} {A : List ℕ} {b : ZMod p}
    {μ z : ZMod p → ℝ} {σ : ZMod p ≃+ ZMod p}
    (D : FifthProfileData U S P a s) (hn : ∀ᶠ n : ℕ in U, ¬ p ∣ n)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b) (hσ : σ b = 1)
    (hL : LabelProfile U S s p μ z) (hsurv : FifthPrimeSurvivor p A r) (h3 : A.length ≤ 3)
    (hphys : Physical p A r s (max (4 / 21) s)
      (fun j => μ (σ.symm (j : ZMod p))) (fun j => z (σ.symm (j : ZMod p))))
    (hsum : (A.map fun j : ℕ => μ (σ.symm (j : ZMod p))).sum = p * P s) :
    FifthProfileShape U S P s := by
  rcases hsurv with ⟨rfl, hA⟩ | ⟨rfl, hA⟩
  · rcases hA with ⟨rfl, hr⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp at h3
    norm_num at hsum
    exfalso
    refine fifth_three_eleven D.hu hr hphys ?_ ?_ <;>
      norm_num <;> linarith [D.h11 hn, D.hi]
  · rcases hA with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp at h3
    norm_num at hsum
    obtain ⟨hm, h₀, h₁, hz⟩ := fifth_three_thirteen D.hl hphys
      (by norm_num; linarith [D.h13 hn])
    norm_num at hm h₀ h₁ hz
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, hn, σ.symm 12, μ, z, ?_, hL, h₀, h₁, hz⟩))))
    filter_upwards [hb] with n hbn
    apply σ.injective
    rw [map_add, hbn, hσ, σ.apply_symm_apply, map_zero]
    decide

end Erdos361.Reciprocal
