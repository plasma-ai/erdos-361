module

public import Erdos361.Exact.FourthProfileZeroData
import Erdos361.Exact.FourthProfileZeroLowerBounds
import Erdos361.Exact.FourthProfileZeroLowerCover
import Erdos361.Exact.FourthProfileZeroMixed
import all Erdos361.UpperBound.Rows.Row0Ranges.G38CellSound
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The fourth join on half-open cells from 2/45 to 7/125 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row0Ranges Row0Ranges.G38Cell Certificates.Row25High

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Trim the short slot to the exact budget and restore it at unit cost. -/
private theorem g38_trimmed (D : FourthZeroData U S P a)
    (ha₀ : 2 / 45 ≤ a) (ha₁ : a ≤ 7 / 125) :
    4 * windowMass P a (7 / 30) + windowMass P a (7 / 30 - 2 * a) ≤
      67 * a / 64 + max 0 (5 * (7 / 30) - 1 - 3 * a) := by
  let v : ℝ := 7 / 30 - 2 * a
  let δ : ℝ := max 0 (5 * (7 / 30) - 1 - 3 * a)
  have hδ₀ : 0 ≤ δ := le_max_left _ _
  have hδ₁ : 5 * (7 / 30) - 1 - 3 * a ≤ δ := le_max_right _ _
  have hδv : δ ≤ v := max_le (by dsimp [v]; linarith) (by dsimp [v]; linarith)
  have hword := fourth_zero_mixed (h := 1) D (by linarith) (sub_nonneg.mpr hδv) le_rfl
    (by push_cast; dsimp [v]; linarith)
  push_cast at hword
  have hrestore := Shared.profile_sub_le D.hP.toIsProfile (sub_le_self v hδ₀)
  have hmon := Shared.profile_monotone D.hP.toIsProfile (show v - δ - a ≤ v - a by linarith)
  change 4 * windowMass P a (7 / 30) + windowMass P a v ≤ 67 * a / 64 + δ
  unfold windowMass at hword ⊢
  linarith only [hword, hrestore, hmon]

/-- A strict gain at the upper endpoint closes every quotient and donor case. -/
private theorem g38_cell_false (D : FourthZeroData U S P a) {c : G38Cell}
    (hl : (c.lo : ℝ) ≤ a) (hu : a < (c.hi : ℝ)) (hc : c.valid) : False := by
  have hP := D.hP
  have hex := D.hm
  obtain ⟨hcl, hlu, hcu, h₂, h₃, h₄, h₈, htypes, hsmall, hgrow, hcont, hfin⟩ := hc
  have hl' := (Rat.cast_le (K := ℝ)).mpr hcl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hcu
  push_cast at hl' hu'
  have hdiv := D.hd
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
  rcases fourth_zero_g38_bounds D (by linarith) (by linarith) with hword | ⟨e, r, b, H⟩
  swap
  · have h := fourth_zero_g38_fixed (c := c) hl hu ha.le hcu hlu H hcont hfin htop hp₃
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
    have h := g38_trimmed D (by linarith) (by linarith)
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

/-- The fourth join cannot attain its limiting mass below 7/125 in the exterior. -/
theorem fourth_profile_zero_lower (D : FourthZeroData U S P a)
    (ha : 2 / 45 ≤ a) (hu : a < 7 / 125) : False := by
  obtain ⟨c, hl, hh, hc⟩ := fourth_zero_g38_cover ha hu
  exact g38_cell_false D hl hh hc

end Erdos361.Reciprocal
