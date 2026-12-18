module

public import Erdos361.Exact.ElevenSideData
import Erdos361.Exact.ElevenSideDoubled
import Erdos361.Exact.ElevenSideLevLeft
import Erdos361.Exact.ElevenSideShellsSeven
import Erdos361.UpperBound.Anchors.A1.ShortPrefix
import Erdos361.UpperBound.Rows.Row21.LeftShells
import Erdos361.UpperBound.Rows.T5b.MixedSix
import Erdos361.UpperBound.Rows.T5b.PureSix
import Erdos361.UpperBound.Rows.T5b.SevenFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict shell bounds between three tenths and seven twenty-thirds

Use the sevenfold, mixed and four-window comparisons in sequence.
At the largest minimum scales a reflected strip replaces the
initial paired windows. Each comparison leaves a shorter prefix
whose translated Lev bound is strict.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared Row21

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem eleven_side_shells (D : ElevenSideData U S P a s) (hs : s ≤ 7 / 23)
    (ha : 39 / 1000 ≤ a) (hb : a ≤ (6 * s - 1) / 15) : False := by
  have hl := D.hl
  have hd := eleven_side_doubled D (by linarith)
  have hpair : WindowPairCapUpTo P a (7 / 23) := fun u v hu _ hv _ => hd u v hu hv
  rcases le_total a (33 / 800) with h₁ | h₁
  · exact eleven_side_sevenfold D.hP D.hS hl hs D.hm ha h₁ hpair
  rcases le_total a (1 / 23) with h₂ | h₂
  · have hmix := T5b.mixedSixGate (t := s - 3 * a) (u := s - 4 * a) D.hP D.hS h₁ (D.hT hs)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hseven := T5b.sevenFourthGate (t := s - 4 * a) D.hP D.hS (by linarith)
      (by linarith) (D.hT hs) (by linarith) (by linarith) (by linarith)
    have hthree := trimmedThree_profile D.hP D.ha.le hs hpair
    have htail : windowMass P a (s - 3 * a) + windowMass P a (s - 4 * a) =
        P (s - 3 * a) - P (s - 5 * a) := by
      unfold windowMass
      rw [show s - 3 * a - a = s - 4 * a by ring, show s - 4 * a - a = s - 5 * a by ring]
      ring
    rcases le_total (s - 1 / 4 - 5 * a / 4) 0 with htrim | htrim
    · rw [max_eq_left htrim] at hthree
      have hp := mixedFlat_prefix_lt D.hP D.hD hl.le hs h₁ h₂
      linarith only [hmix, hseven, hthree, htail, hp, D.hm]
    · rw [max_eq_right htrim] at hthree
      have hp := mixedTrim_prefix_lt D.hP D.hD hl.le hs h₁ h₂
      linarith only [hmix, hseven, hthree, htail, hp, D.hm]
  have h02 := hd s (s - 2 * a) (by linarith) (by linarith) (by linarith)
  have h11 := hd (s - a) (s - a) (by linarith) (by linarith) (by linarith)
  have h3 := T5b.pureSixGate (t := s - 3 * a) D.hP D.hS (by linarith) (by linarith) D.hR
    (by linarith) (by linarith)
  have hp := fourWindow_prefix_lt D.hP D.hD hl.le hs h₂ (by linarith) (by linarith)
  simp only [windowMass] at h02 h11 h3
  rw [show s - a - a = s - 2 * a by ring] at h11
  rw [show s - 2 * a - a = s - 3 * a by ring] at h02
  rw [show s - 3 * a - a = s - 4 * a by ring] at h3
  linarith only [h02, h11, h3, hp, D.hm]

theorem eleven_side_shifted (D : ElevenSideData U S P a s) (hs : s ≤ 7 / 23)
    (ha₀ : min (8 / 125) (8 * bound s / 7) ≤ a) : False := by
  have hs₀ := D.hl
  have ha₁ := D.hb
  have ha : 24 / 385 ≤ a := by
    refine (le_min (by norm_num) ?_).trans ha₀
    unfold bound
    linarith
  let v := (1 + a) / 2 - s
  have hv₀ : 0 ≤ v := by dsimp [v]; linarith
  have hva : a ≤ v := by dsimp [v]; linarith
  have hvs : v ≤ s - a := by dsimp [v]; linarith
  have hd := eleven_side_doubled D (by linarith) s v (by linarith) hv₀ (by dsimp [v]; linarith)
  have hstrip := A1.strip (t := s - a) (u := v) D.hP hv₀ (by dsimp [v]; linarith)
  have hnonneg : 0 ≤ 1 - a - 4 * v := by dsimp [v]; linarith
  rw [max_eq_right hnonneg] at hstrip
  let t := min (v - a) ((1 + a) / 6)
  have ht₀ : 0 ≤ t := le_min (by linarith) (by linarith)
  have ht₁ : t ≤ v - a := min_le_left _ _
  have htb : t ≤ (1 + a) / 6 := min_le_right _ _
  have hsix := T5b.pureSixGate D.hP D.hS (by linarith) (by linarith) D.hR ht₀ (by linarith)
  have hupper := profile_sub_le D.hP.toIsProfile ht₁
  have hlower := profile_monotone D.hP.toIsProfile (show t - a ≤ v - a - a by linarith)
  have htrim : v - a - t ≤ max 0 (s - 2 * a - (1 + a) / 6) := by
    dsimp only [t]
    rcases le_total (v - a) ((1 + a) / 6) with h | h
    · rw [min_eq_left h, sub_self]
      exact le_max_left _ _
    · rw [min_eq_right h]
      exact (show v - a - (1 + a) / 6 ≤ s - 2 * a - (1 + a) / 6 by linarith).trans
        (le_max_right _ _)
  have htop : v - a - a = 1 / 2 - s - (3 / 2) * a := by dsimp [v]; ring
  rw [htop] at hlower
  simp only [windowMass] at hd hsix
  have hscore : P s ≤ s - 1 / 4 - 3 * a / 44 + max 0 (s - 2 * a - (1 + a) / 6) +
      P (1 / 2 - s - (3 / 2) * a) := by
    have hv : (v : ℝ) = (1 + a) / 2 - s := rfl
    linarith only [hd, hstrip, hsix, hupper, hlower, htrim, hv]
  rcases le_total (8 / 125 : ℝ) (8 * bound s / 7) with hbranch | hbranch
  · rw [min_eq_left hbranch] at ha₀
    rcases le_total (s - 2 * a - (1 + a) / 6) 0 with h | h
    · rw [max_eq_left h] at hscore
      have hp := shiftedHighFlat_prefix_lt D.hP D.hD D.hl.le hs ha₀ D.hb
      linarith only [D.hm, hscore, hp]
    · rw [max_eq_right h] at hscore
      have hp := shiftedHighTrim_prefix_lt D.hP D.hD D.hl.le hs ha₀ D.hb
      linarith only [D.hm, hscore, hp]
  · rw [min_eq_right hbranch] at ha₀
    have hclip : (32 / 77) * s - a ≤ 24 / 385 := by unfold bound at ha₀; linarith
    rcases le_total (s - 2 * a - (1 + a) / 6) 0 with h | h
    · rw [max_eq_left h] at hscore
      have hp := shiftedLowFlat_prefix_lt D.hP D.hD D.hl.le hs ha D.hb hclip
      linarith only [D.hm, hscore, hp]
    · rw [max_eq_right h] at hscore
      have hp := shiftedLowTrim_prefix_lt D.hP D.hD D.hl.le hs ha D.hb hclip
      linarith only [D.hm, hscore, hp]

end Erdos361.Reciprocal
