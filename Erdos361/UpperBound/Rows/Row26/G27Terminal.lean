module

public import Erdos361.UpperBound.Rows.Row21.Basic
public import Erdos361.UpperBound.Rows.Row26.Basic
public import Erdos361.UpperBound.Rows.Row26.G27TerminalData

import Erdos361.UpperBound.Rows.T5b.Lev
import Erdos361.UpperBound.Rows.T5b.Reverse
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The G27 terminal strips

In the terminal range the first and third windows pair, and the second pairs with itself. The
ninefold estimate finishes the lower part of the range. In the upper part, let
`u = (1 + a)/2 - s`. The twofold sumset of the members of `(u, s-a]` reflects about `(1-a)/2`,
so the original strip has at most half its width. Padding accounts for the shifted bottom
window. The remaining prefix through `u-2a` is bounded by the translated Lev branches. -/

@[expose] public section

open Filter

namespace Erdos361.G27

open Shared Certificates Certificates.LevBranches

/-- The combined cap on the first three windows. -/
theorem three_windows_le {P : ℝ → ℝ} {s a : ℝ} (ha : 0 ≤ a) (h3 : 3 * a ≤ s)
    (hbudget : 4 * s - 1 ≤ 5 * a) (hpair : WindowPairCapUpTo P a s) :
    P s - P (s - 3 * a) ≤ 3 * a / 4 := by
  have h02 := hpair s (s - 2 * a) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  have h11 := hpair (s - a) (s - a) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  simp only [windowMass] at h02 h11
  rw [show s - 2 * a - a = s - 3 * a by ring] at h02
  rw [show s - a - a = s - 2 * a by ring] at h11
  linarith

/-- The terminal strip score after the doubled and sixfold caps. -/
theorem strip_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a ρ : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hu : 0 ≤ (1 + a) / 2 - s)
    (hstrip : (1 + a) / 2 - s ≤ s - a)
    (hpair : WindowPairCapUpTo P a s) (hsix : windowMass P a (s - 2 * a) ≤ ρ * a) :
    P s ≤ s - 1 / 4 + (ρ - 1 / 4) * a + P (1 / 2 - s - 3 * a / 2) := by
  have hz := hpair s ((1 + a) / 2 - s) (by linarith) le_rfl hu (by linarith) (by linarith)
  have h := T5b.shortPrefix_bound hP ha (by linarith) (by linarith) hz hsix
  linarith

/-- The terminal translated Lev comparison on multiples of 420. -/
theorem strip_lev420 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (ha₀ : 63 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hclip : 6 * s - 1 ≤ 13 * a) :
    s - 1 / 4 + (167 / 1000 - 1 / 4) * a + P (1 / 2 - s - 3 * a / 2) ≤ Row21.bound s := by
  have h := T5b.levScore g27Terminal420_extra g27Terminal420_steps
    (by norm_num [g27Terminal420, NQ.val_ofFrac]) rfl hP hD
    (by simpa [g27Terminal420, NQ.val_ofFrac] using hs₀)
    (by simpa [g27Terminal420, NQ.val_ofFrac] using hs₁)
    (by simpa [g27Terminal420, NQ.val_ofFrac] using ha₀)
    (by simpa [g27Terminal420, NQ.val_ofFrac] using ha₁)
    (fun r hr _ _ => by
      simp only [g27Terminal420, List.mem_singleton] at hr
      subst r
      norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      linarith)
    (by
      norm_num [g27Terminal420, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      linarith)
    (by simp [g27Terminal420])
  have ht : g27Terminal420.top s a = 1 / 2 - s - 3 * a / 2 := by
    norm_num [g27Terminal420, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
    ring
  rw [ht] at h
  norm_num [g27Terminal420, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  unfold Row21.bound
  linarith

/-- The terminal translated Lev comparison on multiples of 4620. -/
theorem strip_lev4620 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 623 / 10000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hclip : 36 * Row26.bound s ≤ 31 * a) :
    s - 1 / 4 + (1 / 6 - 1 / 4) * a + P (1 / 2 - s - 3 * a / 2) ≤ Row26.bound s := by
  have h := T5b.levScore g27Terminal4620_extra g27Terminal4620_steps
    (by norm_num [g27Terminal4620, NQ.val_ofFrac]) rfl hP hD
    (by simpa [g27Terminal4620, NQ.val_ofFrac] using hs₀)
    (by simpa [g27Terminal4620, NQ.val_ofFrac] using hs₁)
    (by simpa [g27Terminal4620, NQ.val_ofFrac] using ha₀)
    (by simpa [g27Terminal4620, NQ.val_ofFrac] using ha₁)
    (fun r hr _ _ => by
      simp only [g27Terminal4620, List.mem_singleton] at hr
      subst r
      norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      unfold Row26.bound at hclip
      linarith)
    (by
      norm_num [g27Terminal4620, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      linarith)
    (by simp [g27Terminal4620])
  have ht : g27Terminal4620.top s a = 1 / 2 - s - 3 * a / 2 := by
    norm_num [g27Terminal4620, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
    ring
  rw [ht] at h
  norm_num [g27Terminal4620, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  unfold Row26.bound
  linarith

/-- The order-thirteen strip reaches its bound at `s = 11/36`, `a = 2/31`,
`b = 3/31`, `p = 1/186` in the bracket from arity 12 to arity 13. -/
theorem terminal4620_tie :
    g27Terminal4620.Alternative (11 / 36) (3 / 31) (2 / 31) (1 / 186) ∧
      (11 / 36 : ℝ) - 1 / 4 + (1 / 6 - 1 / 4) * (2 / 31) + 1 / 186 = Row26.bound (11 / 36) := by
  constructor
  · refine Or.inr (Or.inr ⟨1, 5, by decide, by decide, by decide, by decide, ?_, Or.inr
      ⟨by decide, ?_, ?_, ?_, Or.inr ⟨12, ?_, by decide, ?_, ?_, ?_⟩⟩⟩)
    all_goals norm_num [g27Terminal4620, Box.top, Box.first, Box.stride, levL, levU,
      SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
  · norm_num [Row26.bound]

/-- The window estimates used by the terminal comparison on multiples of 420. -/
structure TerminalCaps420 (P : ℝ → ℝ) (a s : ℝ) : Prop where
  /-- Two doubled windows at the combined budget. -/
  doubled : WindowPairCapUpTo P a s
  /-- The sixfold cap for the upper part of the scale band. -/
  sixfold : 6 * s - 1 ≤ 13 * a → windowMass P a (s - 2 * a) ≤ (167 / 1000) * a
  /-- The ninefold cap on the trimmed bottom window. -/
  ninefold : windowMass P a (min (s - 3 * a) ((1 + a) / 9)) ≤ (59 / 500) * a

/-- The window estimates used by the terminal comparison on multiples of 4620. -/
structure TerminalCaps4620 (P : ℝ → ℝ) (a s : ℝ) : Prop where
  /-- Two doubled windows at the combined budget. -/
  doubled : WindowPairCapUpTo P a s
  /-- The sixfold cap for the upper part of the scale band. -/
  sixfold : 36 * Row26.bound s ≤ 31 * a → windowMass P a (s - 2 * a) ≤ a / 6
  /-- The ninefold cap at every terminal scale. -/
  ninefold : windowMass P a (s - 3 * a) ≤ (7 / 60) * a
  /-- The stronger ninefold cap above `127/2000`. -/
  ninefoldStrong : 127 / 2000 ≤ a → windowMass P a (s - 3 * a) ≤ a / 9

/-- The terminal range of row 21 follows from its doubled, sixfold and ninefold estimates. -/
theorem terminal420 {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (hcaps : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 63 / 1000 ≤ a → a ≤ 327 / 5000 →
      Row21.bound s < P s → TerminalCaps420 P a s) :
    ScaledPrefixBound 420 s (Row21.bound s) (63 / 1000) (327 / 5000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hD := hclass.mono fun _ hn => hn.1
  obtain ⟨hpair, hsix, hnine⟩ := hcaps U S P a hP hD ha₀ ha₁ hex
  refine hex.not_ge ?_
  rcases le_total (6 * s - 1) (13 * a) with ha | ha
  · exact (strip_score hP (by linarith) (by linarith) (by linarith) hpair
      (hsix ha)).trans (strip_lev420 hP hD hs₀ hs₁ ha₀ ha₁ ha)
  have hthree := three_windows_le (by linarith) (by linarith) (by linarith) hpair
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hbottom : windowMass P a (s - 3 * a) = P (s - 3 * a) := by
    have hz' : P (s - 3 * a - a) = 0 := hz _ (by linarith)
    rw [windowMass, hz', sub_zero]
  obtain ⟨-, htrim, -⟩ := windowMassBounds U S P _ a hP.toIsProfile
    (leastPositive_actualPeriod hP (by linarith : 0 < a))
  have htail := htrim _ _ (min_le_left (s - 3 * a) ((1 + a) / 9))
  rw [hbottom] at htail
  rcases le_total (s - 3 * a) ((1 + a) / 9) with h | h
  · rw [min_eq_left h] at htail hnine
    unfold Row21.bound
    linarith
  · rw [min_eq_right h] at htail hnine
    unfold Row21.bound
    linarith

/-- The terminal range of row 26 follows from its doubled, sixfold and ninefold estimates. -/
theorem terminal4620 {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (hcaps : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) →
      max (623 / 10000) ((9 * s - 1) / 28) ≤ a → a ≤ 327 / 5000 →
      Row26.bound s < P s → TerminalCaps4620 P a s) :
    ScaledPrefixBound 4620 s (Row26.bound s) (max (623 / 10000) ((9 * s - 1) / 28))
      (327 / 5000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hD := hclass.mono fun _ hn => hn.1
  obtain ⟨hpair, hsix, hnine, hstrong⟩ := hcaps U S P a hP hD ha₀ ha₁ hex
  have ha₀' := (le_max_left (623 / 10000) ((9 * s - 1) / 28)).trans ha₀
  refine hex.not_ge ?_
  rcases le_total (36 * Row26.bound s) (31 * a) with h | h
  · exact (strip_score hP (by linarith) (by linarith) (by linarith) hpair
      (by linarith [hsix h])).trans (strip_lev4620 hP hD hs₀ hs₁ ha₀' ha₁ h)
  have hthree := three_windows_le (by linarith) (by linarith) (by linarith) hpair
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hbottom : windowMass P a (s - 3 * a) = P (s - 3 * a) := by
    have hz' : P (s - 3 * a - a) = 0 := hz _ (by linarith)
    rw [windowMass, hz', sub_zero]
  rcases le_total a (127 / 2000) with ha | ha
  · rw [hbottom] at hnine
    unfold Row26.bound
    linarith
  · have hh := hstrong ha
    rw [hbottom] at hh
    linarith

end Erdos361.G27
