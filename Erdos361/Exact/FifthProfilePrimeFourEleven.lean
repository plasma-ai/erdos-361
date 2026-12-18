module

public import Erdos361.Exact.FifthProfilePrimeCheckData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Four labels modulo eleven on the fifth band -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.Band5Transport

/-- Each surviving support has the form zero, one, two and three
times a unit. Ten copies of the unit, or two copies each of the
last two labels, complete the shifted target. -/
private theorem eleven_four_words {r : ℕ} {A : List ℕ} (m : ℕ → ℝ)
    (ha : FifthPrimeSurvivor 11 A r) (h4 : 4 ≤ A.length) :
    ∃ u v w : ℕ, (A.map m).sum = m 0 + m u + m v + m w ∧
      0 ∈ A ∧ (u ≠ 0 ∧ u ∈ A) ∧ (v ≠ 0 ∧ v ∈ A) ∧ (w ≠ 0 ∧ w ∈ A) ∧
      label 11 (List.replicate 10 u) = shiftedTarget 11 r ∧
      label 11 [v, v, w, w] = shiftedTarget 11 r ∧
      ((completes 11 A u u = true ∧ (r = 0 ∨ completes 11 A 0 0 = true)) ∨
        (completes 11 A 0 0 = true ∧ completes 11 A v v = true ∧
          completes 11 A w w = true)) := by
  rcases ha with ⟨-, ha⟩ | ⟨he, -⟩
  · rcases ha with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at h4
    · exact ⟨10, 9, 8, by simp; ac_rfl, by decide⟩
    · exact ⟨1, 2, 3, by simp; ac_rfl, by decide⟩
    · exact ⟨4, 8, 1, by simp; ac_rfl, by decide⟩
    · exact ⟨9, 7, 5, by simp; ac_rfl, by decide⟩
  · contradiction

/-- At least three labels have at most half the available residues.
The shifted words and the onset bounds then contradict the interval
lower bound, using a doubled zero label when its mass exceeds half. -/
theorem fifth_profile_prime_four_eleven {r : ℕ} {A : List ℕ} {t : ℝ} {m z : ℕ → ℝ}
    (ha : FifthPrimeSurvivor 11 A r) (h4 : 4 ≤ A.length) (ht : 4 / 21 ≤ t) (_hu : t < 1 / 5)
    (hphys : Physical 11 A r t (4 / 21) m z)
    (hm : (11 : ℝ) * (t - 1 / 6) ≤ (A.map m).sum)
    (hhalf : ∀ i ∈ A, Completes 11 A i i → m i ≤ (t - z i) / 2 + z 0 / 4)
    (hdouble : ∀ i ∈ A, t < 2 * m i → ∀ W, Word A W → (2 * i + W.sum) % 11 = 1 →
      1 ≤ 2 * (t - m i) + (W.map z).sum) : False := by
  obtain ⟨u, v, w, hsum, h0, hu, hv, hw, hu₁, hvw, hcase⟩ := eleven_four_words m ha h4
  rw [hsum] at hm
  have hpair : Word A [v, v, w, w] := by simp [Word, hv.1, hv.2, hw.1, hw.2]
  have h₁ := hphys.shifted (List.replicate 10 u) (by simp [Word, hu.1, hu.2]) hu₁
  have h₂ := hphys.shifted _ hpair hvw
  norm_num [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h₁ h₂
  have hα := hphys.onset_nonneg 0 h0
  have hb₁ := hphys.box u hu.2
  have hb₂ := hphys.box v hv.2
  have hb₃ := hphys.box w hw.2
  have hh (i : ℕ) (hi : i ∈ A) (hc : completes 11 A i i = true) :
      m i ≤ (t - z i) / 2 + z 0 / 4 :=
    hhalf i hi (by simpa [completes, Completes, List.any_eq_true] using hc)
  rcases hcase with ⟨hc, hr | hz⟩ | ⟨hz, hv', hw'⟩
  · rcases le_or_gt (2 * m 0) t with h | h
    · linarith [hh u hu.2 hc]
    · have hd := hdouble 0 h0 h _ hpair (by simpa [label, shiftedTarget, hr] using hvw)
      norm_num at hd
      linarith
  · linarith [hh u hu.2 hc, hh 0 h0 hz]
  · linarith [hh 0 h0 hz, hh v hv.2 hv', hh w hw.2 hw']

end Erdos361.Reciprocal
