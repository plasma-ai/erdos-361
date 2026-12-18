module

public import Erdos361.UpperBound.Rows.Row0Ranges.Assembly
public import Erdos361.UpperBound.Rows.Row0Ranges.G38Cell
import Erdos361.UpperBound.Rows.Row0Ranges.UpperExteriorG38
import Erdos361.UpperBound.Shared.Profile

/-! # Soundness of one G38 scale cell -/

@[expose] public section

open Filter

namespace Erdos361.Row0Ranges

open Certificates.Row25High G38Cell

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Every slot above the fourth window holds at least one copy of its donor. -/
private theorem upper_word (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) (ht : a ≤ 7 / 30 - 3 * a) {d k : ℕ} {w : ℝ} {ρ : ZMod d}
    (D : Row25.HighDonor U S P a (7 / 30 - 3 * a) w d k ρ)
    (hp : 0 < P (7 / 30 - 3 * a)) (hd : d ∣ 4620) (hk : k ≤ 2)
    (i j l : ℕ) (hn : 5 ≤ i + j + l)
    (hfit : (i : ℝ) * (7 / 30) + j * (7 / 30 - a) + l * (7 / 30 - 2 * a) < 1 + a) :
    (i : ℝ) * windowMass P a (7 / 30) + j * windowMass P a (7 / 30 - a) +
      l * windowMass P a (7 / 30 - 2 * a) ≤ a := by
  let v : Fin (i + j + l) → ℝ := Fin.append
    (Fin.append (fun _ : Fin i => 7 / 30) (fun _ : Fin j => 7 / 30 - a))
    (fun _ : Fin l => 7 / 30 - 2 * a)
  have hv (z : Fin (i + j + l)) : 7 / 30 - 3 * a ≤ v z := by
    refine Fin.addCases (motive := fun z => 7 / 30 - 3 * a ≤ v z) (fun x => ?_) (fun x => ?_) z
    · refine Fin.addCases (motive := fun x => 7 / 30 - 3 * a ≤ v (Fin.castAdd l x))
        (fun _ => ?_) (fun _ => ?_) x <;> simp [v] <;> linarith
    · simp [v]; linarith
  have h := Row25.HighDonor.word_le hP hdiv ha D (ha.le.trans ht) hp hd
    (by omega : 2 ≤ i + j + l) (fun z => (ha.le.trans ht).trans (hv z))
    (by simpa [v, Fin.sum_univ_add, nsmul_eq_mul, mul_sub] using hfit) (fun _ => 1)
    (fun z => by simpa using hv z) (by simp; omega)
  simpa [v, Fin.sum_univ_add, nsmul_eq_mul] using h

/-- The checked row bounds and the actual quotient disjunction cover the cell. -/
theorem G38Cell.scaled (c : G38Cell) (hc : c.valid) : Range c.lo c.hi := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ hl hu hex
  obtain ⟨hcl, hlu, hcu, h₂, h₃, h₄, h₈, htypes, hsmall, hgrow, hcont, hfin⟩ := hc
  have hl' := (Rat.cast_le (K := ℝ)).mpr hcl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hcu
  push_cast at hl' hu'
  have hdiv := hS.mono fun _ hn => hn.1
  have h4620 := hdiv.mono fun _ hn => (by decide : 4620 ∣ 60060).trans hn
  have ha : 0 < a := by linarith
  have ht : a ≤ 7 / 30 - 3 * a := by linarith
  have hpt : c.box.Contains (7 / 30) a := by
    dsimp [Cell.Contains, box]
    push_cast
    refine ⟨by norm_num, by norm_num, ?_, ?_, by linarith⟩ <;> linarith
  have hz₀ : 0 < (c.box.zLo : ℝ) := by dsimp [box]; push_cast; linarith
  have hz₁ : 0 < (c.box.zHi : ℝ) := by dsimp [box]; push_cast; linarith
  have htop := g38_top_quarter hP hdiv (by linarith) (by linarith)
  have hm₁ := g38_fivefold hP hdiv (by linarith) (by linarith)
  have hm₂ := Row25.high_pure_row hP h4620 ha hpt hz₀ hz₁ h₂
  have hp₃ := Row25.high_donor_row hP h4620 hpt ha hz₀ hz₁ (by norm_num; linarith) h₃
  norm_num at hm₂ hp₃
  have hm₁₂ : windowMass P a (7 / 30 - a) + windowMass P a (7 / 30 - 2 * a) ≤ (c.pair : ℝ) := by
    rw [pair, Rat.cast_min]
    push_cast
    apply le_min (by linarith)
    have h := g38_two_windows hP hdiv (by linarith) (by linarith)
    rcases le_total 0 (7 / 30 - a - (1 + 2 * a) / 6) with h' | h'
    · rw [max_eq_right h'] at h
      exact le_max_of_le_right (by linarith)
    · rw [max_eq_left h'] at h
      exact le_max_of_le_left (by linarith)
  have hsum : P (7 / 30) = windowMass P a (7 / 30) + windowMass P a (7 / 30 - a) +
      windowMass P a (7 / 30 - 2 * a) + P (7 / 30 - 3 * a) := by
    unfold windowMass
    rw [show 7 / 30 - a - a = 7 / 30 - 2 * a by ring,
      show 7 / 30 - 2 * a - a = 7 / 30 - 3 * a by ring]
    ring
  rcases g38_mixed_bounds hP hdiv hex (by linarith) (by linarith) with hword | ⟨e, r, b, H⟩
  swap
  · have h := c.fixed_le hl hu ha.le hcu hlu H hcont hfin htop hp₃
    linarith only [h, hsum, hm₁₂, hex]
  have hp₄ : P (7 / 30 - 4 * a) ≤ (c.last : ℝ) := by
    rcases h₄ with ⟨hc', hn⟩ | ⟨hc', hd⟩
    · have hh := (Rat.cast_le (K := ℝ)).mpr hc'
      push_cast at hh
      rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)]
      exact_mod_cast hn
    · have hh := (Rat.cast_le (K := ℝ)).mpr hc'
      push_cast at hh
      simpa using Row25.high_donor_row hP h4620 hpt ha hz₀ hz₁ (by norm_num; linarith) hd
  have hmixed : 4 * windowMass P a (7 / 30) + windowMass P a (7 / 30 - 2 * a) ≤
      (c.mixed : ℝ) := by
    have h := g38_trimmed_mixed hP hdiv hex (by linarith) (by linarith)
    rw [mixed, Rat.cast_max]
    push_cast
    rcases le_total 0 (5 * (7 / 30) - 1 - 3 * a) with h' | h'
    · rw [max_eq_right h'] at h
      exact le_max_of_le_right (by linarith)
    · rw [max_eq_left h'] at h
      exact le_max_of_le_left (by linarith)
  have hlarge (p : P (7 / 30 - 3 * a) ≤ (c.large : ℝ)) : False := by
    rcases hgrow with h | h
    · have hh := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hh
      unfold windowMass at hword
      rw [show 7 / 30 - 3 * a - a = 7 / 30 - 4 * a by ring] at hword
      change 4 * windowMass P a (7 / 30) + (P (7 / 30 - 3 * a) - P (7 / 30 - 4 * a)) ≤ a at hword
      linarith only [hword, hp₄, hm₁₂, hh, p, hsum, hex, hu]
    · have hh := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hh
      linarith only [hmixed, hm₁, hm₂, hh, p, hsum, hex, hu]
  have hwidth : 7 / 30 - 3 * a - a ≤ (c.width : ℝ) := by push_cast [width]; linarith
  rcases Row25.high_donor hP ha ht hwidth with hn | ⟨w, d, k, ρ, hp, hdk, D⟩
  · exact hlarge (hn.trans (by exact_mod_cast h₈))
  by_cases hk : 3 ≤ k
  · have hmem := Row25.high_donor_type_mem D.step_pos D.parameter_pos hdk
    have hc' := List.all_eq_true.mp htypes (d, k) hmem
    have hs : donorTypeOK c.box 3 d k c.large = true := by
      simpa [show ¬ k < 3 by omega] using hc'
    apply hlarge
    exact Row25.high_donor_type_le hP h4620 hpt ha hz₀ hz₁ (i := 3)
      (by simpa using D) (by simpa using hp) hs
  have hd₇ := (Nat.le_mul_of_pos_right d D.parameter_pos).trans hdk
  have hdD : d ∣ 4620 := by have := D.step_pos; interval_cases d <;> decide
  have word := upper_word hP h4620 ha ht D hp hdD (by omega)
  have h₁ := word 3 1 1 (by decide) (by norm_num; linarith)
  norm_num at h₁
  rcases hsmall with h | ⟨hlo, h⟩
  · have h₂ := word 2 3 0 (by decide) (by norm_num; linarith)
    have h₃ := word 0 0 7 (by decide) (by norm_num; linarith)
    norm_num at h₂ h₃
    have hh := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hh
    linarith only [h₁, h₂, h₃, hsum, hex, hp₃, hh, hu]
  · have hlo' := (Rat.cast_lt (K := ℝ)).mpr hlo
    push_cast at hlo'
    have h₂ := word 2 1 3 (by decide) (by norm_num; linarith)
    have h₃ := word 0 5 1 (by decide) (by norm_num; linarith)
    norm_num at h₂ h₃
    have hh := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hh
    linarith only [h₁, h₂, h₃, hsum, hex, hp₃, hh, hu]

end Erdos361.Row0Ranges
