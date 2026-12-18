module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Rows.Row24.ZoneThree
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.Anchors.A6.Large
import Erdos361.UpperBound.Rows.Row18.Main
import Erdos361.UpperBound.Rows.Row24.Cap
import Erdos361.UpperBound.Rows.Row24.SixfoldStepTwo
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: the three-window reduction in Z4

Excess at the cutoff forces the prefix maximum above 10/23 by `A6.profile_le_large`. Its
position relative to the least scale gives the three windows and their budgets. The terminal
triangle uses the same prefix-maximum bound and a separate donor floor.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At the right endpoint of the cutoff interval, row 18 gives the row 24 bound. -/
theorem profile_le_fourNinths (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) : P (4 / 9) ≤ (5 * (4 / 9 : ℝ) - 1) / 11 := by
  have h210 : ∀ᶠ n in U, 210 ∣ n := h420.mono fun _ hn => (by decide : 210 ∣ 420).trans hn
  have h := Row18.profile_le_right hP h210 (s := 4 / 9) (by norm_num) le_rfl ha
  norm_num at h ⊢
  exact h

/-- In Z4 the anchor at 10/23 is in the range of `A6.profile_le_large`. The
site bound gives the lower bound on the prefix maximum from the row 24 excess. -/
theorem exists_z4_prefixTop (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs : 61 / 140 ≤ s) (ha : s / 4 < a) (hex : (5 * s - 1) / 11 < P s) :
    ∃ (y : ℕ → ℕ) (b : ℝ), P s + 211 / 644 ≤ b ∧ b ≤ s ∧ P b = P s ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
      ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊s * n⌋₊ ∧
        prefixMembers (S n) ⌊s * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n) := by
  obtain ⟨y, b, -, hb, heq, hlim, -, hprefix⟩ :=
    exists_prefixTop (s := s) hP (by linarith only [hs]) (by linarith only [hs, hex])
  have hW := A6.profile_le_large hP h420 (by linarith)
  have hbelow : 10 / 23 < b := by
    by_contra! h
    have hmono := profile_monotone hP.toIsProfile h
    linarith only [hs, hex, heq, hW, hmono]
  have hsite := profile_sub_le hP.toIsProfile hbelow.le
  exact ⟨y, b, by linarith only [heq, hW, hsite], hb, heq, hlim, hprefix.mono fun _ hn => hn.2⟩

/-- The three windows at the limiting maximum carry the prefix, with the pair cap on
the two lower windows and the word budgets of the Z4 reduction. -/
theorem z4_windowRows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : s / 4 < a) (ha₁ : a ≤ 17 / 133)
    (hex : (5 * s - 1) / 11 < P s) {b : ℝ} (hb₀ : P s + 211 / 644 ≤ b)
    (hb₁ : b ≤ s) (heq : P b = P s) :
    let X := windowMass P a b
    let Z := windowMass P a (b - a)
    let V := windowMass P a (b - 2 * a)
    3 * a < b ∧ b < 4 * a ∧ P s = X + Z + V ∧ P (b - 2 * a) = V ∧
      Z + V ≤ a / 2 ∧ 3 * b - 3 * a < 1 ∧ 4 * b - 7 * a < 1 ∧ 2 * b < 1 + a := by
  dsimp only
  have hb₃ : 3 * a < b := by linarith
  have hb₄ : b < 4 * a := by linarith
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (b - 3 * a) (by linarith)
  have hcap := windowPairCap hP h420 hs₀ hs₁ hex (by linarith)
  refine ⟨hb₃, hb₄, ?_, ?_, hcap _ _ (by linarith) (by linarith) (by linarith),
    by linarith, by linarith, by linarith⟩
  · unfold windowMass
    rw [show b - a - a = b - 2 * a by ring, show b - 2 * a - a = b - 3 * a by ring, hz]
    linarith only [heq]
  · unfold windowMass
    rw [show b - 2 * a - a = b - 3 * a by ring, hz, sub_zero]

/-- The donor floor of the terminal triangle. The donor exceeds the shell vacancy
by at least the excess over the row bound. -/
theorem terminalVacancy_lt (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (_hs₀ : 37 / 84 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (13 - 24 * s) / 19 ≤ a)
    (ha₁ : a ≤ 17 / 133) (hex : (5 * s - 1) / 11 < P s) :
    s - (1 + 2 * a) / 3 - P s + P ((1 + 2 * a) / 3) + (8 - 18 * s) / 33 <
      P ((1 - 4 * a) / 3) := by
  have hentry := A5.entry hP h420 (by linarith) (by linarith)
  linarith

/-- Reflection in `n - x_n` and the defining edge of the terminal triangle force
the donor mass above one eighth of the available width. -/
theorem terminalDonor_width_lt (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 37 / 84 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : (13 - 24 * s) / 19 ≤ a)
    (ha₁ : a ≤ 17 / 133) (hex : (5 * s - 1) / 11 < P s) :
    (1 - 7 * a) / 3 < 8 * P ((1 - 4 * a) / 3) := by
  have hL := terminalVacancy_lt hP h420 hs₀ hs₁ ha₀ ha₁ hex
  have hreflect := reflectedShell_minimum hP (by linarith) 1
    (t := (1 + 2 * a) / 3) (s := s) (by linarith) (by linarith)
  push_cast at hreflect
  rw [max_eq_left (by linarith)] at hreflect
  linarith

/-- With this width and Lev's lower span bound, the terminal donor type has `d * k ≤ 7`. -/
theorem terminalDonor_type_le {w : ℝ} {d k : ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 37 / 84 ≤ s) (hs₁ : s ≤ 4 / 9)
    (ha₀ : (13 - 24 * s) / 19 ≤ a) (ha₁ : a ≤ 17 / 133)
    (hex : (5 * s - 1) / 11 < P s) (hw : w ≤ (1 - 7 * a) / 3)
    (hspan : (d : ℝ) * k * P ((1 - 4 * a) / 3) ≤ w) : d * k ≤ 7 := by
  have hW := terminalDonor_width_lt hP h420 hs₀ hs₁ ha₀ ha₁ hex
  have hp : 0 < P ((1 - 4 * a) / 3) := by linarith
  have hprod : (d : ℝ) * k < 8 := lt_of_mul_lt_mul_right (hspan.trans_lt (hw.trans_lt hW)) hp.le
  have hprod' : d * k < 8 := by exact_mod_cast hprod
  exact Nat.le_of_lt_succ hprod'

/-- Z4 reduces to the lower-scale three-window argument and the two pieces above
`17ρ/15`. The upper pieces meet at `s = 2468/5575`. -/
theorem profile_le_z4_of_pieces (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : s / 4 < a) (ha₁ : a ≤ 17 / 133)
    (hlow : s < 4 / 9 → a ≤ 17 / 15 * ((5 * s - 1) / 11) → P s ≤ (5 * s - 1) / 11)
    (hsixfold : s ≤ 2468 / 5575 → 17 / 15 * ((5 * s - 1) / 11) ≤ a →
      P s ≤ (5 * s - 1) / 11)
    (hterminal : 37 / 84 ≤ s → (13 - 24 * s) / 19 ≤ a → P s ≤ (5 * s - 1) / 11) :
    P s ≤ (5 * s - 1) / 11 := by
  rcases lt_or_eq_of_le hs₁ with hs | rfl
  · rcases le_or_gt a (17 / 15 * ((5 * s - 1) / 11)) with ha | ha
    · exact hlow hs ha
    rcases le_or_gt s (2468 / 5575) with hcut | hcut
    · exact hsixfold hcut ha.le
    · exact hterminal (by linarith) (by linarith)
  · exact profile_le_fourNinths hP h420 (by linarith)

/-- Z4 reduces to the low-scale and terminal pieces. -/
theorem profile_le_z4_of_low_and_terminal (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : s / 4 < a) (ha₁ : a ≤ 17 / 133)
    (hlow : s < 4 / 9 → a ≤ 17 / 15 * ((5 * s - 1) / 11) → P s ≤ (5 * s - 1) / 11)
    (hterminal : 37 / 84 ≤ s → (13 - 24 * s) / 19 ≤ a → P s ≤ (5 * s - 1) / 11) :
    P s ≤ (5 * s - 1) / 11 :=
  profile_le_z4_of_pieces hP h420 hs₀ hs₁ ha₀ ha₁ hlow
    (fun hs ha => profile_le_sixfold hP h420 hs₀ hs ha ha₁) hterminal

end Erdos361.Row24
