module

public import Erdos361.Exact.ElevenSideData
import Erdos361.Exact.ElevenSideDoubled
import Erdos361.Exact.ElevenSideLevRight
import Erdos361.Exact.ElevenSideLow
import Erdos361.Exact.ElevenSideTripled
import Erdos361.Exact.ElevenSideWindowsSeven
import Erdos361.UpperBound.Rows.T5b.PureSix
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict window comparisons above seven twenty-thirds

Pair the top windows in reverse, then charge the next windows at
the sixth or seventh power rate. Each resulting shorter prefix
gives a strict bound. On the ninth wedge the direct estimate also
suffices strictly below the switching scale.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row21 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem side_reverse (D : ElevenSideData U S P a s) (hd : WindowPairCap P a)
    (k : ℕ) {t : ℝ} (ht : t ≤ s) (hb : 4 * t - 1 ≤ (2 * (k : ℝ) - 1) * a) :
    P s ≤ (k : ℝ) * a / 4 + (s - t) + P (t - k * a) := by
  have h := reverseWindows D.hP.toIsProfile D.ha.le hd t k (by linarith [D.hu, D.ha]) hb
  rw [sum_windowMass_range] at h
  linarith only [h, profile_sub_le D.hP.toIsProfile ht]

private theorem side_six (D : ElevenSideData U S P a s) (ha : s / 11 ≤ a)
    {t : ℝ} (ht : 0 ≤ t) (hb : 6 * t ≤ 1 + a) : P t - P (t - a) ≤ 2 / 11 * a :=
  T5b.pureSixGate D.hP D.hS (by linarith [D.hl]) (by linarith [D.hb]) D.hR ht hb

private theorem side_ten (D : ElevenSideData U S P a s) (hs : 7 / 23 < s)
    (ha : s / 11 ≤ a) (hb : a ≤ s / 10) (hd : WindowPairCap P a) : False := by
  have hu := D.hu
  have hfive := side_reverse D hd 5 le_rfl (by norm_num; linarith)
  norm_num at hfive
  have h5 := side_six (t := s - 5 * a) D ha (by linarith) (by linarith)
  have h6 := side_six (t := s - 6 * a) D ha (by linarith) (by linarith)
  rw [show s - 5 * a - a = s - 6 * a by ring] at h5
  rw [show s - 6 * a - a = s - 7 * a by ring] at h6
  have hp := tenthRight_prefix_lt D.hP D.hD hs.le hu (by linarith)
    (by linarith) hb (eleven_side_ten_bound D hb)
  linarith only [hfive, h5, h6, hp, D.hm]

private theorem side_nine (D : ElevenSideData U S P a s) (hs : 7 / 23 < s)
    (ha : s / 10 ≤ a) (hb : a ≤ (6 * s - 1) / 25) (hd : WindowPairCap P a) : False := by
  have hu := D.hu
  have hgate := eleven_side_tripled D (by linarith)
  let z (i : ℕ) := windowMass P a (s - (i : ℝ) * a)
  have hpairs (i j : ℕ) (hi : i ≤ 8) (hj : j ≤ i) (hij : i + j = 9) :
      z i + z j ≤ 4 / 11 * a := by
    have hi' : (i : ℝ) ≤ 8 := by exact_mod_cast hi
    have hj' : (j : ℝ) ≤ i := by exact_mod_cast hj
    have hij' : (i : ℝ) + j = 9 := by exact_mod_cast hij
    exact hgate _ _ (by linarith [mul_le_mul_of_nonneg_right hi' D.ha.le])
      (by linarith [mul_le_mul_of_nonneg_right hj' D.ha.le])
      (sub_le_self _ (mul_nonneg (Nat.cast_nonneg j) D.ha.le))
      (by linarith [congrArg (fun x : ℝ => x * a) hij'])
      (Or.inr (by linarith))
  have h54 := hpairs 5 4 (by decide) (by decide) (by decide)
  rcases lt_or_ge a (22 * bound s / 39) with hsmall | hsmall
  · have h04 : z 0 + z 4 ≤ a / 2 := by
      simpa [z] using hd s (s - 4 * a) (by linarith) (by linarith) (by linarith)
    have h81 := hpairs 8 1 (by decide) (by decide) (by decide)
    have h72 := hpairs 7 2 (by decide) (by decide) (by decide)
    have h63 := hpairs 6 3 (by decide) (by decide) (by decide)
    have hnest : z 5 ≤ z 4 := (windowMassBounds (U : Filter ℕ) S P _ a D.hP.toIsProfile
      (leastPositive_actualPeriod D.hP D.ha)).1 (by norm_num; linarith)
    have hsum : ∑ i ∈ Finset.range 9, z i = P s :=
      (windowTelescoping D.hP s 9 (by norm_num; linarith)).symm
    norm_num [Finset.sum_range_succ] at hsum
    linarith only [h04, h81, h72, h63, h54, hnest, hsum, hsmall, D.hm]
  have htail : z 5 + z 4 = P (s - 4 * a) - P (s - 6 * a) := by
    norm_num [z, windowMass]
    rw [show s - 4 * a - a = s - 5 * a by ring, show s - 5 * a - a = s - 6 * a by ring]
    ring
  unfold bound at hsmall
  rcases le_total s (1 / 4 + 7 * a / 4) with hr | hr
  · have hfour := side_reverse D hd 4 le_rfl (by norm_num; linarith)
    norm_num at hfour
    have hp := ninthRight_prefix_lt D.hP D.hD hs.le hu (by linarith)
      (by linarith) (by linarith) (by linarith)
    linarith only [hfour, h54, htail, hp, D.hm]
  · have hfour := side_reverse D hd 4 hr (by norm_num; linarith)
    norm_num at hfour
    have hbot := profile_monotone D.hP.toIsProfile (sub_le_sub_right hr (4 * a))
    have hp := ninthTrimRight_prefix_lt D.hP D.hD hs.le hu (by linarith)
      (by linarith) (by linarith) (by linarith)
    linarith only [hfour, hbot, h54, htail, hp, D.hm]

private theorem side_six_windows (D : ElevenSideData U S P a s) (hs : 7 / 23 < s)
    (ha : (6 * s - 1) / 25 ≤ a) (hb : a ≤ 41 / 1000) (hd : WindowPairCap P a) : False := by
  have hu := D.hu
  have hfour := side_reverse D hd 4 le_rfl (by norm_num; linarith)
  norm_num at hfour
  have h6 := side_six (t := s - 4 * a) D (by linarith) (by linarith) (by linarith)
  rw [show s - 4 * a - a = s - 5 * a by ring] at h6
  have hp := sixRight_prefix_lt D.hP D.hD hs.le hu (by linarith) hb (by linarith) (by linarith)
  linarith only [hfour, h6, hp, D.hm]

private theorem side_seven_trim (D : ElevenSideData U S P a s) (hs : 7 / 23 < s)
    (ha : 41 / 1000 ≤ a) (hd : WindowPairCap P a) {c : ℝ}
    (hc₀ : 4 * a ≤ c) (hc₁ : c ≤ s) (hdouble : 4 * c - 5 * a ≤ 1)
    (hsix : 6 * (c - 3 * a) ≤ 1 + a) :
    P s ≤ (3 / 4 + 2 / 11 + 1 / 6) * a + (s - c) + P (c - 5 * a) := by
  have hu := D.hu
  have hthree := side_reverse D hd 3 hc₁ (by norm_num; linarith)
  norm_num at hthree
  have h6 := side_six (t := c - 3 * a) D (by linarith) (by linarith) hsix
  have h7 := eleven_side_seven (t := c - 4 * a) D.hP D.hS ha D.hb (D.hR' hs)
    (by linarith) (by linarith) (by linarith)
  unfold windowMass at h7
  rw [show c - 3 * a - a = c - 4 * a by ring] at h6
  rw [show c - 4 * a - a = c - 5 * a by ring] at h7
  linarith only [hthree, h6, h7]

private theorem side_seven_windows (D : ElevenSideData U S P a s) (hs : 7 / 23 < s)
    (ha : 41 / 1000 ≤ a) (hb : a ≤ (4 * s - 1) / 5) (hd : WindowPairCap P a) : False := by
  have hu := D.hu
  rcases le_total a (433 / 10000) with h | h
  · have hfour := side_reverse D hd 4 le_rfl (by norm_num; linarith)
    norm_num at hfour
    have h7 := eleven_side_seven (t := s - 4 * a) D.hP D.hS ha D.hb (D.hR' hs)
      (by linarith) (by linarith) (by linarith)
    unfold windowMass at h7
    rw [show s - 4 * a - a = s - 5 * a by ring] at h7
    have hp := sevenRight_prefix_lt D.hP D.hD hs.le hu ha h (by linarith)
    linarith only [hfour, h7, hp, D.hm]
  rcases le_total a (1 / 23) with ht | ht
  · have htrim := side_seven_trim (c := 1 / 6 + 19 * a / 6) D hs ha hd
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [show 1 / 6 + 19 * a / 6 - 5 * a = 1 / 6 - 11 * a / 6 by ring] at htrim
    have hp := sevenSixTrimRight_prefix_lt D.hP D.hD hs.le hu h ht (by linarith)
    linarith only [htrim, hp, D.hm]
  · have htrim := side_seven_trim (c := 1 / 4 + 5 * a / 4) D hs ha hd
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [show 1 / 4 + 5 * a / 4 - 5 * a = 1 / 4 - 15 * a / 4 by ring] at htrim
    have hp := sevenDoubleTrimRight_prefix_lt D.hP D.hD hs.le hu ht (by linarith) (by linarith)
    linarith only [htrim, hp, D.hm]

private theorem side_four (D : ElevenSideData U S P a s) (hs : 7 / 23 < s)
    (ha : (4 * s - 1) / 5 ≤ a) (hb : a ≤ (6 * s - 1) / 15)
    (hd : WindowPairCap P a) : False := by
  have hu := D.hu
  have hthree := side_reverse D hd 3 le_rfl (by norm_num; linarith)
  norm_num at hthree
  have h6 := side_six (t := s - 3 * a) D (by linarith) (by linarith) (by linarith)
  rw [show s - 3 * a - a = s - 4 * a by ring] at h6
  have hp := fourWindowRight_prefix_lt D.hP D.hD hs.le hu (by linarith) (by linarith) hb ha
  linarith only [hthree, h6, hp, D.hm]

theorem eleven_side_windows (D : ElevenSideData U S P a s) (hs : 7 / 23 < s)
    (ha : s / 11 ≤ a) (hb : a ≤ (6 * s - 1) / 15) : False := by
  have hd := eleven_side_doubled D ha
  rcases le_total a (s / 10) with h | h
  · exact side_ten D hs ha h hd
  rcases le_total a ((6 * s - 1) / 25) with h' | h'
  · exact side_nine D hs h h' hd
  rcases le_total a (41 / 1000) with h | h
  · exact side_six_windows D hs h' h hd
  rcases le_total a ((4 * s - 1) / 5) with h' | h'
  · exact side_seven_windows D hs h h' hd
  · exact side_four D hs h' hb hd

end Erdos361.Reciprocal
