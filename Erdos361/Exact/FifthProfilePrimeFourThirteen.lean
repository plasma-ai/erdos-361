module

public import Erdos361.Exact.FifthProfilePrimeCheckData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Four labels modulo thirteen on the fifth band -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.Band5Transport

/-- The positive labels are the first three multiples of a unit.
Twelve copies of the unit, six of the second label, or four of
the third label reach the same shifted target. -/
private theorem thirteen_four_words {r : ℕ} {A : List ℕ} (m : ℕ → ℝ)
    (ha : FifthPrimeSurvivor 13 A r) (h4 : 4 ≤ A.length) :
    ∃ u v w : ℕ, (A.map m).sum = m 0 + m u + m v + m w ∧
      0 ∈ A ∧ (u ≠ 0 ∧ u ∈ A) ∧ (v ≠ 0 ∧ v ∈ A) ∧ (w ≠ 0 ∧ w ∈ A) ∧
      label 13 (List.replicate 12 u) = shiftedTarget 13 r ∧
      label 13 (List.replicate 6 v) = shiftedTarget 13 r ∧
      label 13 [w, w, w, w] = shiftedTarget 13 r ∧ (v + v) % 13 ∉ A ∧
      ((r = 0 ∧ (2 * u + [w, w, w, u].sum) % 13 = 1 ∧ completes 13 A v v = true) ∨
        ((2 * u + [w, w, w, w].sum) % 13 = 1 ∧ completes 13 A 0 0 = true ∧
          completes 13 A w w = true) ∨
        (completes 13 A 0 0 = true ∧ completes 13 A u u = true)) := by
  rcases ha with ⟨he, -⟩ | ⟨-, ha⟩
  · contradiction
  rcases ha with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp at h4
  · exact ⟨12, 11, 10, by simp; ac_rfl, by decide⟩
  · exact ⟨1, 2, 3, by simp; ac_rfl, by decide⟩
  · exact ⟨9, 5, 1, by simp; ac_rfl, by decide⟩
  · exact ⟨8, 3, 11, by simp; ac_rfl, by decide⟩

/-- The third nonzero label starts late. A second loss comes
from a fiber that can be completed with three more labels. -/
theorem fifth_profile_prime_four_thirteen {r : ℕ} {A : List ℕ} {t : ℝ} {m z : ℕ → ℝ}
    (ha : FifthPrimeSurvivor 13 A r) (h4 : 4 ≤ A.length) (ht : 4 / 21 ≤ t) (hu : t < 1 / 5)
    (hphys : Physical 13 A r t (4 / 21) m z)
    (hm : (13 : ℝ) * (t - 1 / 6) ≤ (A.map m).sum)
    (hhalf : ∀ i ∈ A, Completes 13 A i i → m i ≤ (t - z i) / 2 + z 0 / 4)
    (hdouble : ∀ i ∈ A, t < 2 * m i → ∀ W, Word A W → (2 * i + W.sum) % 13 = 1 →
      1 ≤ 2 * (t - m i) + (W.map z).sum) : False := by
  obtain ⟨u, v, w, hsum, h0, hu₁, hv, hw, h₁, h₂, h₃, hvv, hcase⟩ :=
    thirteen_four_words m ha h4
  rw [hsum] at hm
  have hword : Word A [w, w, w, w] := by simp [Word, hw.1, hw.2]
  have hz₁ := hphys.shifted (List.replicate 12 u) (by simp [Word, hu₁.1, hu₁.2]) h₁
  have hz₂ := hphys.shifted (List.replicate 6 v) (by simp [Word, hv.1, hv.2]) h₂
  have hz₃ := hphys.shifted _ hword h₃
  norm_num [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hz₁ hz₂ hz₃
  have hα := hphys.onset_nonneg 0 h0
  have hwz := hphys.box w hw.2
  have hw₀ := hphys.mass_nonneg w hw.2
  have hv₂ := hphys.pair v hv.2 v hv.2 (Or.inl hvv)
  have hh (i : ℕ) (hi : i ∈ A) (hc : completes 13 A i i = true) :
      m i ≤ (t - z i) / 2 + z 0 / 4 :=
    hhalf i hi (by simpa [completes, Completes, List.any_eq_true] using hc)
  rcases hcase with ⟨rfl, hwu, hc⟩ | ⟨hwu, hc, hw'⟩ | ⟨hc, hu'⟩
  · have hzero : 2 * m 0 ≤ t := by
      by_contra! h
      have hd := hphys.zero h _ hword h₃
      norm_num at hd
      linarith only [hd, h, hu, hwz, hw₀]
    have hunit : 2 * m u ≤ t := by
      by_contra! h
      have hd := hdouble u hu₁.2 h [w, w, w, u] (by simp [Word, hu₁.1, hu₁.2, hw.1, hw.2]) hwu
      norm_num at hd
      linarith only [hd, h, hu, hwz, hw₀, hphys.box u hu₁.2]
    linarith only [hzero, hunit, hh v hv.2 hc, hwz, hz₂, hz₃, hα, ht, hm]
  · have hunit : 2 * m u ≤ t := by
      by_contra! h
      have hd := hdouble u hu₁.2 h _ hword hwu
      norm_num at hd
      linarith only [hd, h, hu, hwz, hw₀]
    linarith only [hh 0 h0 hc, hh w hw.2 hw', hunit, hv₂, hz₃, hα, ht, hm]
  · linarith only [hh 0 h0 hc, hh u hu₁.2 hu', hv₂, hwz, hz₁, hz₃, hα, ht, hm]

end Erdos361.Reciprocal
