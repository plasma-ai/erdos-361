module

public import Erdos361.Exact.ElevenSideData
import Erdos361.Exact.ElevenSideDoubled
import Erdos361.Exact.ElevenSideLevLeft
import Erdos361.Exact.ElevenSideLow
import Erdos361.Exact.ElevenSideTripled
import Erdos361.Exact.ElevenSideWedgesEight
import Erdos361.UpperBound.Rows.Row21.LeftShells
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The seventh, eighth and ninth wedges at equality in Row 21

The two reverse arrangements constrain the minimum to a closed
range in each wedge. A direct window comparison or a strict score
on a shorter prefix then excludes every remaining scale.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row21 Shared

theorem eleven_side_wedges {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : ElevenSideData U S P a s)
    (hs : s ≤ 7 / 23) (ha : s / 10 < a) (hb : a ≤ 39 / 1000) : False := by
  have hl := D.hl
  have hpos := D.ha
  have hm := D.hm
  have hm' := hm
  unfold bound at hm'
  have htrip := eleven_side_tripled D hb
  have hdouble := eleven_side_doubled D (by linarith)
  let z (i : ℕ) := windowMass P a (s - (i : ℝ) * a)
  obtain ⟨hL, hU⟩ := eleven_side_low_bounds D hb
  have hk₀ : (⌊s / a⌋₊ : ℝ) * a ≤ s := (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity))
  have hk₁ : s < ((⌊s / a⌋₊ : ℝ) + 1) * a :=
    (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one (s / a))
  have h7 : 7 ≤ ⌊s / a⌋₊ := Nat.le_floor (by rw [le_div_iff₀ hpos]; push_cast; linarith)
  have h9 : ⌊s / a⌋₊ ≤ 9 := by
    have h : s / a < (10 : ℕ) := (div_lt_iff₀ hpos).mpr (by push_cast; linarith)
    have h' := (Nat.floor_lt (by positivity : 0 ≤ s / a)).mpr h
    omega
  generalize ⌊s / a⌋₊ = K at hL hU hk₀ hk₁ h7 h9
  have hL' : 12 * s - 9 / 5 ≤ 59 * a :=
    hL.trans (mul_le_mul_of_nonneg_right (by
      linarith only [show (K : ℝ) ≤ 9 by exact_mod_cast h9]) hpos.le)
  have hdoubleSlot (i j : ℕ) (hi : 0 ≤ s - (i : ℝ) * a) (hj : 0 ≤ s - (j : ℝ) * a)
      (hb : 2 * ((s - (i : ℝ) * a) + (s - (j : ℝ) * a)) ≤ 1 + a) :
      z i + z j ≤ a / 2 :=
    hdouble _ _ hi hj hb
  have h03 := hdoubleSlot 0 3 (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith only [hL', hs])
  have h12 := hdoubleSlot 1 2 (by norm_num; linarith) (by norm_num; linarith)
    (by norm_num; linarith only [hL', hs])
  have htripSlot (i j : ℕ) (hi : i ≤ K) (hij : j ≤ i)
      (hb : 3 * ((s - (i : ℝ) * a) + (s - (j : ℝ) * a)) ≤ 1 + a) :
      z i + z j ≤ 4 / 11 * a :=
    htrip _ _ (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hpos.le).trans hk₀))
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hpos.le) _)
      (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hpos.le)) hb (Or.inr (by linarith))
  have hsix (i : ℕ) (hi : i ≤ K) (hb : 6 * (s - (i : ℝ) * a) ≤ 1 + a) :
      z i ≤ (2 / 11 : ℝ) * a := by
    have h := htripSlot i i hi le_rfl (by linarith only [hb])
    linarith only [h]
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, z i = P s - P (s - (k : ℝ) * a) :=
    sum_windowMass_range P a s k
  have hzero (k : ℕ) (hk : s - (k : ℝ) * a ≤ a) : P (s - (k : ℝ) * a) = 0 :=
    profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ hk
  rcases (show K = 7 ∨ K = 8 ∨ K = 9 by omega) with rfl | rfl | rfl <;>
    norm_num at hL hU hk₀ hk₁
  · have h43 := htripSlot 4 3 (by decide) (by decide) (by norm_num; linarith)
    rcases lt_or_ge a (22 * bound s / 31) with hr | hr
    · have h16 := htripSlot 6 1 (by decide) (by decide) (by norm_num; linarith)
      have h25 := htripSlot 5 2 (by decide) (by decide) (by norm_num; linarith)
      have h4 := hsix 4 (by decide) (by norm_num; linarith)
      have hsum := hsum 7
      have hzero := hzero 7 (by norm_num; linarith)
      norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsum hzero
      unfold bound at hr
      linarith only [h03, h16, h25, h4, hsum, hzero, hr, hm']
    · have hthree := trimmedThree_profile D.hP hpos.le hs
        (fun u v hu _ hv _ => hdouble u v hu hv)
      have htail : z 3 + z 4 = P (s - 3 * a) - P (s - 5 * a) := by
        norm_num [z, windowMass]
        rw [show s - 3 * a - a = s - 4 * a by ring, show s - 4 * a - a = s - 5 * a by ring]
        ring
      unfold bound at hr
      have hs' : s ≤ 2409 / 8000 := by linarith
      have ha : 6 / 155 ≤ a := by linarith
      rcases le_total (s - 1 / 4 - 5 * a / 4) 0 with h | h
      · rw [max_eq_left h] at hthree
        have hp := seventhFlat_prefix_lt D.hP D.hD hl.le hs' ha hb
        linarith only [hthree, htail, h43, hp, hm]
      · rw [max_eq_right h] at hthree
        have hp := seventhTrim_prefix_lt D.hP D.hD hl.le hs' ha hb
        linarith only [hthree, htail, h43, hp, hm]
  · have h4 := hsix 4 (by decide) (by norm_num; linarith)
    rcases le_total a ((s - 53 / 410) / 5) with hr | hr
    · have h17 := htripSlot 7 1 (by decide) (by decide) (by norm_num; linarith)
      have h26 := htripSlot 6 2 (by decide) (by decide) (by norm_num; linarith)
      have h5 := hsix 5 (by decide) (by norm_num; linarith)
      have hsum := hsum 8
      have hzero := hzero 8 (by norm_num; linarith)
      norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsum hzero
      linarith only [h03, h17, h26, h4, h5, hsum, hzero, hr, hl, hs, hm']
    · have ha : 7 / 205 ≤ a := by linarith
      have h5 : z 5 ≤ a / 7 := by
        simpa [z] using eleven_side_eight (t := s - 5 * a) D.hP D.hS ha hb D.hl hs hm D.hlow
          (by linarith) (by linarith)
      have hp := eighth_prefix_lt D.hP D.hD hl.le hs ha (by linarith) (by linarith)
      have hsum := hsum 6
      norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
      linarith only [h03, h12, h4, h5, hsum, hp, hm]
  · have h45 := htripSlot 5 4 (by decide) (by decide) (by norm_num; linarith)
    have hp := ninth_prefix_lt D.hP D.hD hl.le hs
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hsum := hsum 6
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    linarith only [h03, h12, h45, hsum, hp, hm]

end Erdos361.Reciprocal
