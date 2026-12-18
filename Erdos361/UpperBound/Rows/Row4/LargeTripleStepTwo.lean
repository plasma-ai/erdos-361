module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Elementary
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Lev-parameter-two donor in the large triple of Row 4

The L3 leaves bound the remaining donor of difference step one and Lev parameter two. The box
proofs below use the dual weights. Adjacent terms with the same weight and the same exclusion
witness are grouped.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row4

open Shared

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- The L3 witnesses exclude the step-one donor with Lev parameter two. -/
theorem largeTriple_stepTwo_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 7 / 60 ≤ a) (ha' : a ≤ 13 / 105) (hH : 1 / 12 < P (23 / 60))
    (hp : 1 / 12 - 5 / 8 * a < P (23 / 60 - 2 * a))
    (hbc : b ≤ 23 / 60 - 2 * a)
    (hw : 2 * P (23 / 60 - 2 * a) ≤ b - a) (hw' : b - a ≤ 3 * P (23 / 60 - 2 * a))
    (hb : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hspan : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hev : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ∧
      differenceStep (prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊) (leastPositive (S n)) = 1 ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ∧
      prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hfill : ∀ h : ℕ, 4 ≤ h → ∀ L R : ℝ, h * a + 4 * (b - a) - 6 * P (23 / 60 - 2 * a) < L →
      R < h * a + (h - 4) * (b - a) + 6 * P (23 / 60 - 2 * a) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, L * n ≤ z → (z : ℝ) ≤ R * n → z ∈ S n) :
    P (23 / 60) ≤ 1 / 12 := by
  set p := P (23 / 60 - 2 * a)
  set w := b - a with hwdef
  have hlim : w ≤ 23 / 60 - 3 * a := by linarith
  have hp₀ : 0 < p := by linarith
  have hpL : 1 / 168 ≤ p := by linarith
  have hpU : p ≤ 1 / 60 := by linarith
  have hwL : 1 / 84 ≤ w := by linarith
  have hwU : w ≤ 1 / 30 := by linarith
  have h₄₂₀ := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hcap := A2.windowPairCap_least hP h₄₂₀ hH (by linarith)
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  let E (i : ℕ) : ℝ := 23 / 60 - i * a / 15
  have hE (i j : ℕ) (hij : i ≤ j) : E j ≤ E i := by
    have hcast : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    have h := mul_le_mul_of_nonneg_right hcast (show 0 ≤ a by linarith)
    dsimp only [E]
    linarith only [h]
  have hshift (i : ℕ) : E i - a = E (i + 15) := by dsimp only [E]; push_cast; ring
  have hbase : P (E 30) = p := by
    rw [show E 30 = 23 / 60 - 2 * a by norm_num [E]; ring]
  have hgoal : P (E 0) = P (23 / 60) := by norm_num [E]
  rw [← hgoal]
  have hwidth (i j : ℕ) (hij : i ≤ j) :
      P (E i) - P (E j) ≤ ((j : ℝ) - i) * a / 15 := by
    have h := profile_sub_le hP.toIsProfile (hE i j hij)
    dsimp only [E] at h
    linarith only [h]
  have hnonneg (i j : ℕ) (hij : i ≤ j) : 0 ≤ P (E i) - P (E j) :=
    sub_nonneg.mpr (profile_monotone hP.toIsProfile (hE i j hij))
  have hwindow (i j : ℕ) (hij : j ≤ i + 15) :
      P (E i) - P (E j) ≤ windowMass P a (E i) := by
    rw [windowMass, hshift]
    linarith only [profile_monotone hP.toIsProfile (hE j (i + 15) hij)]
  have hwindowDonor (i : ℕ) (hi : E (i + 15) ≤ a) :
      P (E i) - P (E 30) + p ≤ windowMass P a (E i) := by
    rw [windowMass, hshift, hzero _ hi, hbase]
    linarith
  have hpair (i j : ℕ) (hi : 0 ≤ E i) (hj : 0 ≤ E j) (hbud : 2 * (E i + E j) ≤ 1 + a) :=
    hcap (E i) (E j) hi hj hbud
  have hreflect (h i j : ℕ) (hh : 2 ≤ h)
      (hlo : 1 - h * b ≤ E j) (hhi : E i ≤ 1 - h * a) : P (E i) - P (E j) ≤ 2 * w - 3 * p := by
    have h := profile_sub_le_of_stepOne_reflection_affine hP hp₀ hb hspan hev hh
      (by norm_num; linarith only [hw]) (by norm_num; linarith only [hw']) hlo hhi
    norm_num at h ⊢
    exact h
  have hforbid (k h i j : ℕ) (hk : 0 < k) (hh : 4 ≤ h)
      (hlo : 1 - (h * a + (h - 4) * w + 6 * p) ≤ k * E j)
      (hhi : k * E i ≤ 1 - (h * a + 4 * w - 6 * p)) (hu : k * E i ≤ 1) :
      P (E i) ≤ P (E j) := profile_le_of_unitBlock hP (hfill h hh) hk hlo hhi hu
  have hfillTarget (h : ℕ) (hh : 4 ≤ h) (hlo : h * a + 4 * w - 6 * p < 1)
      (hhi : 1 < h * a + (h - 4) * w + 6 * p) : False := by
    obtain ⟨n, hn, hnot⟩ := ((hfill h hh 1 1 hlo hhi).and hP.omits).exists
    exact hnot (hn n (by simp) (by simp))
  -- Box tree.
  rcases le_or_gt a (101 / 840) with hsplit | hsplit
  · rcases le_or_gt p (19 / 1680) with hsplit | hsplit
    · rcases le_or_gt w (19 / 840) with hsplit | hsplit
      · have hr0 : (P (E 8) - P (E 23)) + (P (E 20) - P (E 30) + p) ≤ (101 / 1680) := by
          have hc := hpair 8 20 (by norm_num [E]; linarith)
            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
          linarith [hwindow 8 23 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
        have hr1 : P (E 0) - P (E 8) ≤ (139 / 6720) := by
          have hr := hreflect 5 0 8 (by decide)
            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
          linarith
        have hb0 := hnonneg 20 23 (by decide)
        have hbound : ((181 / 2240) : ℝ) ≤ 1 / 12 := by norm_num
        linear_combination 1 * hr0 +
          1 * hr1 +
          1 * hb0 +
          hbase +
          hbound
      · rcases le_or_gt a (199 / 1680) with hsplit | hsplit
        · rcases le_or_gt p (29 / 3360) with hsplit | hsplit
          · linarith
          · rcases le_or_gt w (47 / 1680) with hsplit | hsplit
            · rcases le_or_gt a (79 / 672) with hsplit | hsplit
              · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
              · rcases le_or_gt p (67 / 6720) with hsplit | hsplit
                · rcases le_or_gt w (17 / 672) with hsplit | hsplit
                  · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
                  · have hr0 : P (E 0) - P (E 12) ≤ (47 / 1680) := by
                      have hr := hreflect 5 0 12 (by decide)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith
                    have hr1 : P (E 12) - P (E 30) ≤ (47 / 1680) := by
                      have hr := hreflect 6 12 30 (by decide)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith
                    have hpcap : p ≤ (67 / 6720) := by linarith
                    have hbound : ((443 / 6720) : ℝ) ≤ 1 / 12 := by norm_num
                    linear_combination 1 * hr0 +
                      1 * hr1 +
                      1 * hpcap +
                      hbase +
                      hbound
                · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
            · have hr0 : P (E 0) - P (E 13) ≤ (1 / 30) := by
                have hr := hreflect 5 0 13 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hr1 : P (E 12) - P (E 30) ≤ (1 / 30) := by
                have hr := hreflect 6 12 30 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hb0 := hnonneg 12 13 (by decide)
              have hpcap : p ≤ (19 / 1680) := by linarith
              have hbound : ((131 / 1680) : ℝ) ≤ 1 / 12 := by norm_num
              linear_combination 1 * hr0 +
                1 * hr1 +
                1 * hb0 +
                1 * hpcap +
                hbase +
                hbound
        · rcases le_or_gt p (29 / 3360) with hsplit | hsplit
          · have hr0 : (P (E 0) - P (E 15)) + (P (E 26) - P (E 30) + p) ≤ (101 / 1680) := by
              have hc := hpair 0 26 (by norm_num [E])
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindow 0 15 (by decide), hwindowDonor 26 (by norm_num [E]; linarith)]
            have hr1 : (P (E 11) - P (E 26)) + (P (E 15) - P (E 30)) ≤ (101 / 1680) := by
              have hc := hpair 11 15 (by norm_num [E]; linarith)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindow 11 26 (by decide), hwindow 15 30 (by decide)]
            have hr2 : P (E 0) - P (E 11) ≤ (397 / 16800) := by
              have hr := hreflect 5 0 11 (by decide)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith
            have hpcap : p ≤ (29 / 3360) := by linarith
            have hbound : ((61 / 800) : ℝ) ≤ 1 / 12 := by norm_num
            linear_combination (1 / 2) * hr0 +
              (1 / 2) * hr1 +
              (1 / 2) * hr2 +
              (1 / 2) * hpcap +
              hbase +
              hbound
          · rcases le_or_gt w (47 / 1680) with hsplit | hsplit
            · rcases le_or_gt a (401 / 3360) with hsplit | hsplit
              · have hr0 : (P (E 1) - P (E 16)) + (P (E 26) - P (E 30) + p) ≤ (401 / 6720) := by
                  have hc := hpair 1 26 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 1 16 (by decide), hwindowDonor 26 (by norm_num [E]; linarith)]
                have hr1 : (P (E 11) - P (E 26)) + (P (E 16) - P (E 30)) ≤ (401 / 6720) := by
                  have hc := hpair 11 16 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 11 26 (by decide), hwindow 16 30 (by decide)]
                have hr2 : P (E 0) - P (E 11) ≤ (47 / 1680) := by
                  have hr := hreflect 5 0 11 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hb0 : P (E 0) - P (E 1) ≤ (401 / 50400) := by
                  have hb := hwidth 0 1 (by decide)
                  norm_num at hb
                  linarith
                have hpcap : p ≤ (19 / 1680) := by linarith
                have hbound : ((2099 / 25200) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination (1 / 2) * hr0 +
                  (1 / 2) * hr1 +
                  (1 / 2) * hr2 +
                  (1 / 2) * hb0 +
                  (1 / 2) * hpcap +
                  hbase +
                  hbound
              · have hr0 : (P (E 0) - P (E 15)) + (P (E 27) - P (E 30) + p) ≤ (101 / 1680) := by
                  have hc := hpair 0 27 (by norm_num [E])
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 0 15 (by decide), hwindowDonor 27 (by norm_num [E]; linarith)]
                have hr1 : (P (E 11) - P (E 26)) + (P (E 16) - P (E 30)) ≤ (101 / 1680) := by
                  have hc := hpair 11 16 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 11 26 (by decide), hwindow 16 30 (by decide)]
                have hr2 : P (E 0) - P (E 11) ≤ (131 / 5376) := by
                  have hr := hreflect 5 0 11 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hb0 : P (E 15) - P (E 16) ≤ (101 / 12600) := by
                  have hb := hwidth 15 16 (by decide)
                  norm_num at hb
                  linarith
                have hb1 := hforbid 2 5 26 27 (by decide) (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                have hpcap : p ≤ (19 / 1680) := by linarith
                have hbound : ((66097 / 806400) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination (1 / 2) * hr0 +
                  (1 / 2) * hr1 +
                  (1 / 2) * hr2 +
                  (1 / 2) * hb0 +
                  (1 / 2) * hb1 +
                  (1 / 2) * hpcap +
                  hbase +
                  hbound
            · have hr0 : P (E 0) - P (E 14) ≤ (47 / 1680) := by
                have hr := hreflect 5 0 14 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hr1 : P (E 12) - P (E 30) ≤ (47 / 1680) := by
                have hr := hreflect 6 12 30 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hb0 := hnonneg 12 14 (by decide)
              have hpcap : p ≤ (19 / 1680) := by linarith
              have hbound : ((113 / 1680) : ℝ) ≤ 1 / 12 := by norm_num
              linear_combination 1 * hr0 +
                1 * hr1 +
                1 * hb0 +
                1 * hpcap +
                hbase +
                hbound
    · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
  · rcases le_or_gt p (19 / 1680) with hsplit | hsplit
    · rcases le_or_gt w (19 / 840) with hsplit | hsplit
      · rcases le_or_gt a (41 / 336) with hsplit | hsplit
        · have hr0 : (P (E 4) - P (E 19)) + (P (E 22) - P (E 30) + p) ≤ (41 / 672) := by
            have hc := hpair 4 22 (by norm_num [E]; linarith)
              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
            linarith [hwindow 4 19 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
          have hr1 : P (E 0) - P (E 7) ≤ (139 / 6720) := by
            have hr := hreflect 5 0 7 (by decide)
              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
            linarith
          have hb0 := hnonneg 4 6 (by decide)
          have hb1 := hnonneg 6 7 (by decide)
          have hb2 := hforbid 1 6 19 22 (by decide) (by decide)
            (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
          have hbound : ((183 / 2240) : ℝ) ≤ 1 / 12 := by norm_num
          linear_combination 1 * hr0 +
            1 * hr1 +
            1 * hb0 +
            1 * hb1 +
            1 * hb2 +
            hbase +
            hbound
        · rcases le_or_gt p (29 / 3360) with hsplit | hsplit
          · rcases le_or_gt w (29 / 1680) with hsplit | hsplit
            · rcases le_or_gt a (59 / 480) with hsplit | hsplit
              · have hr0 : (P (E 7) - P (E 22)) + (P (E 19) - P (E 30) + p) ≤ (59 / 960) := by
                  have hc := hpair 7 19 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 7 22 (by decide), hwindowDonor 19 (by norm_num [E]; linarith)]
                have hr1 : P (E 0) - P (E 7) ≤ (179 / 13440) := by
                  have hr := hreflect 5 0 7 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hb0 := hnonneg 19 22 (by decide)
                have hbound : ((67 / 896) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination 1 * hr0 +
                  1 * hr1 +
                  1 * hb0 +
                  hbase +
                  hbound
              · have hr0 : (P (E 4) - P (E 19)) + (P (E 22) - P (E 30) + p) ≤ (13 / 210) := by
                  have hc := hpair 4 22 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 4 19 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
                have hr1 : P (E 1) - P (E 7) ≤ (37 / 3840) := by
                  have hr := hreflect 5 1 7 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hb0 : P (E 0) - P (E 1) ≤ (13 / 1575) := by
                  have hb := hwidth 0 1 (by decide)
                  norm_num at hb
                  linarith
                have hb1 := hnonneg 4 6 (by decide)
                have hb2 := hnonneg 6 7 (by decide)
                have hb3 := hforbid 1 6 19 22 (by decide) (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                have hbound : ((32173 / 403200) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination 1 * hr0 +
                  1 * hr1 +
                  1 * hb0 +
                  1 * hb1 +
                  1 * hb2 +
                  1 * hb3 +
                  hbase +
                  hbound
            · have hr0 : (P (E 9) - P (E 24)) + (P (E 18) - P (E 30) + p) ≤ (13 / 210) := by
                have hc := hpair 9 18 (by norm_num [E]; linarith)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith [hwindow 9 24 (by decide), hwindowDonor 18 (by norm_num [E]; linarith)]
              have hr1 : P (E 0) - P (E 9) ≤ (179 / 13440) := by
                have hr := hreflect 5 0 9 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hb0 := hnonneg 18 23 (by decide)
              have hb1 := hnonneg 23 24 (by decide)
              have hbound : ((337 / 4480) : ℝ) ≤ 1 / 12 := by norm_num
              linear_combination 1 * hr0 +
                1 * hr1 +
                1 * hb0 +
                1 * hb1 +
                hbase +
                hbound
          · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
      · have hr0 : P (E 0) - P (E 12) ≤ (139 / 6720) := by
          have hr := hreflect 5 0 12 (by decide)
            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
          linarith
        have hr1 : P (E 14) - P (E 30) ≤ (139 / 6720) := by
          have hr := hreflect 6 14 30 (by decide)
            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
          linarith
        have hb0 : P (E 12) - P (E 14) ≤ (26 / 1575) := by
          have hb := hwidth 12 14 (by decide)
          norm_num at hb
          linarith
        have hpcap : p ≤ (19 / 1680) := by linarith
        have hbound : ((3487 / 50400) : ℝ) ≤ 1 / 12 := by norm_num
        linear_combination 1 * hr0 +
          1 * hr1 +
          1 * hb0 +
          1 * hpcap +
          hbase +
          hbound
    · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim

end Erdos361.Row4
