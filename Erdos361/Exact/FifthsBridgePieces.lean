module

public import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The elementary windows away from three equality scales

Pieces L1 through L13, E2, E4, E3a, E3b and C1 use only the cap at the least period. -/

@[expose] public section

namespace Erdos361.Reciprocal


variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The elementary window pieces of row 5. -/
theorem fifths_bridge_pieces (hP : StandingProfile U S P a) (hcap : WindowPairCap P a)
    (ha : 1 / 24 ≤ a) (h₄₅ : a ≠ 2 / 45) (h₃₅ : a ≠ 2 / 35) (h₁₀ : a ≠ 1 / 10)
    (hrange : (a ≤ 223 / 5000) ∨ (23 / 500 ≤ a ∧ a ≤ 999 / 20000) ∨
      (517 / 10000 ≤ a ∧ a ≤ 333 / 5000) ∨ (143 / 2000 ≤ a ∧ a < 2 / 25) ∨
      (429 / 5000 ≤ a ∧ a ≤ 58 / 625) ∨ (953 / 10000 ≤ a ∧ a ≤ 103 / 1015)) :
    P (59 / 140) < 1 / 10 := by
  have hpos : 0 < a := by linarith
  have hcut (K : ℕ) (ht : 59 / 140 ≤ ((K : ℝ) + 1) * a)
      (hb : 4 * (59 / 140) - 1 ≤ (2 * (K : ℝ) - 1) * a) :
      P (59 / 140) ≤ (K : ℝ) * a / 4 :=
    windowBound hP hpos.le hcap (59 / 140) K (by linarith) ht hb
  have hclip (K : ℕ) (ht : (1 + (2 * (K : ℝ) - 1) * a) / 4 ≤ 59 / 140)
      (hb : (1 + (2 * (K : ℝ) - 1) * a) / 4 ≤ ((K : ℝ) + 1) * a) :
      P (59 / 140) ≤ (K : ℝ) * a / 4 + (59 / 140 - (1 + (2 * (K : ℝ) - 1) * a) / 4) := by
    have h := windowBound hP hpos.le hcap ((1 + (2 * (K : ℝ) - 1) * a) / 4) K
      (by linarith) hb (by
        ring_nf
        exact le_rfl)
    have hshell := Shared.profile_sub_le hP.toIsProfile ht
    linarith
  rcases hrange with h | h | h | h | h | h
  · rcases le_total a (59 / 1400) with h₁ | h₁
    · -- L1, ten windows with the bottom slot separate.
      have hb := windowBound_bottom hP hpos.le hcap (59 / 140) 10 (by norm_num)
        (by linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
      norm_num at hb
      linarith
    rcases lt_or_gt_of_ne h₄₅ with h₂ | h₂
    · -- L2, nine windows at the cutoff.
      have hb := hcut 9 (by norm_num; linarith) (by norm_num; linarith)
      norm_num at hb
      linarith
    -- L3, eight windows and reflection through `n - 4 x_n`.
    have hb := windowBound hP hpos.le hcap (9 * a) 8 (by linarith)
      (by norm_num) (by norm_num; linarith)
    have hshell := reflectedShell_minimum hP hpos 4 (s := 59 / 140) (t := 9 * a)
      (by linarith) (by linarith)
    norm_num at hb hshell
    have hm : max ((1 - 4 * a) / 2 - 9 * a) (59 / 140 - (1 - 4 * a) / 2) < 1 / 10 - 2 * a :=
      max_lt (by linarith) (by linarith)
    linarith
  · obtain ⟨hlo, hhi⟩ := h
    rcases le_total a (59 / 1260) with h₁ | h₁
    · -- L4, nine windows with the bottom slot separate.
      have hb := windowBound_bottom hP hpos.le hcap (59 / 140) 9 (by norm_num)
        (by linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
      norm_num at hb
      linarith
    -- L5, eight windows at the cutoff.
    have hb := hcut 8 (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb
    linarith
  · obtain ⟨hlo, hhi⟩ := h
    rcases le_total a (1 / 19) with h₁ | h₁
    · -- L6, seven windows and reflection through `n - 3 x_n`.
      have hb := windowBound hP hpos.le hcap (8 * a) 7 (by linarith)
        (by norm_num) (by norm_num; linarith)
      have hshell := reflectedShell_minimum hP hpos 3 (s := 59 / 140) (t := 8 * a)
        (by linarith) (by linarith)
      norm_num at hb hshell
      have hm : max ((1 - 3 * a) / 2 - 8 * a) (59 / 140 - (1 - 3 * a) / 2) < 1 / 10 - 7 * a / 4 :=
        max_lt (by linarith) (by linarith)
      linarith
    rcases le_total a (24 / 455) with h₂ | h₂
    · -- L7, seven windows at the clipped cutoff.
      have hb := hclip 7 (by norm_num; linarith) (by norm_num; linarith)
      norm_num at hb
      linarith
    rcases lt_or_gt_of_ne h₃₅ with h₃ | h₃
    · -- L8, seven windows at the cutoff.
      have hb := hcut 7 (by norm_num; linarith) (by norm_num; linarith)
      norm_num at hb
      linarith
    rcases le_total a (1 / 17) with h₄ | h₄
    · -- L9, six windows and reflection through `n - 3 x_n`.
      have hb := windowBound hP hpos.le hcap (7 * a) 6 (by linarith)
        (by norm_num) (by norm_num; linarith)
      have hshell := reflectedShell_minimum hP hpos 3 (s := 59 / 140) (t := 7 * a)
        (by linarith) (by linarith)
      norm_num at hb hshell
      have hm : max ((1 - 3 * a) / 2 - 7 * a) (59 / 140 - (1 - 3 * a) / 2) < 1 / 10 - 6 * a / 4 :=
        max_lt (by linarith) (by linarith)
      linarith
    rcases le_total a (24 / 385) with h₅ | h₅
    · -- L10, six windows at the clipped cutoff.
      have hb := hclip 6 (by norm_num; linarith) (by norm_num; linarith)
      norm_num at hb
      linarith
    -- L11, six windows at the cutoff.
    have hb := hcut 6 (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb
    linarith
  · obtain ⟨hlo, hhi⟩ := h
    rcases le_total a (8 / 105) with h₁ | h₁
    · -- L12, five windows at the clipped cutoff.
      have hb := hclip 5 (by norm_num; linarith) (by norm_num; linarith)
      norm_num at hb
      linarith
    -- L13, five windows at the cutoff.
    have hb := hcut 5 (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb
    linarith
  · obtain ⟨hlo, hhi⟩ := h
    rcases lt_or_ge a (5 / 56) with h₁ | h₁
    · -- E2, four clipped windows with reflection through `n - 2 x_n`.
      have hb := windowBound hP hpos.le hcap ((1 + 7 * a) / 4) 4 (by linarith)
        (by norm_num; linarith) (by norm_num; linarith)
      have hshell := reflectedShell_minimum hP hpos 2 (s := 59 / 140) (t := (1 + 7 * a) / 4)
        (by linarith) (by linarith)
      norm_num at hb hshell
      have hm : max ((1 - 2 * a) / 2 - (1 + 7 * a) / 4) (59 / 140 - (1 - 2 * a) / 2) < 1 / 10 - a :=
        max_lt (by linarith) (by linarith)
      linarith
    -- E4, four staggered windows with reflection through `n - 2 x_n`.
    have hb := staggeredWindows hP hpos hcap (59 / 140) 4 2 (by norm_num) (by norm_num)
      (by norm_num; linarith)
    norm_num at hb
    rcases hb with hb | hb | hb <;> linarith only [hb, hhi, h₁]
  · obtain ⟨hlo, hhi⟩ := h
    rcases le_total a (24 / 245) with h₁ | h₁
    · -- E3a, four windows at the clipped cutoff.
      have hb := hclip 4 (by norm_num; linarith) (by norm_num; linarith)
      norm_num at hb
      linarith
    rcases lt_or_gt_of_ne h₁₀ with h₂ | h₂
    · -- E3b, four windows at the cutoff.
      have hb := hcut 4 (by norm_num; linarith) (by norm_num; linarith)
      norm_num at hb
      linarith
    -- C1, three clipped windows with reflection through `n - 2 x_n`.
    have hb := windowBound hP hpos.le hcap ((1 + 5 * a) / 4) 3 (by linarith)
      (by norm_num; linarith) (by norm_num; linarith)
    have hshell := reflectedShell_minimum hP hpos 2 (s := 59 / 140) (t := (1 + 5 * a) / 4)
      (by linarith) (by linarith)
    norm_num at hb hshell
    have hm : max ((1 - 2 * a) / 2 - (1 + 5 * a) / 4) (59 / 140 - (1 - 2 * a) / 2) < 1 / 10 - 3 * a / 4 :=
      max_lt (by linarith) (by linarith)
    linarith

end Erdos361.Reciprocal
