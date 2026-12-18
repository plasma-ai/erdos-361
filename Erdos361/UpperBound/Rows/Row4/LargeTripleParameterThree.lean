module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Elementary
import Erdos361.UpperBound.Rows.Row4.Donor
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Erdos361.UpperBound.Rows.T7.DonorPurity
import Mathlib.Tactic.FinCases
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Lev-parameter-three donor in the large triple of Row 4

The L2 leaves bound the remaining donor of difference step one and Lev parameter three. The
box proofs below use the dual weights. Adjacent terms with the same weight and the same
exclusion witness are grouped.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row4

open Shared

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- The L2 witnesses exclude the step-one donor with Lev parameter three. -/
theorem largeTriple_parameterThree_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 9 ≤ a) (ha' : a ≤ 16 / 135) (hH : 1 / 12 < P (23 / 60))
    (hp : 1 / 12 - 5 / 8 * a < P (23 / 60 - 2 * a))
    (hbc : b ≤ 23 / 60 - 2 * a)
    (hw : 3 * P (23 / 60 - 2 * a) ≤ b - a) (hw' : b - a ≤ 4 * P (23 / 60 - 2 * a))
    (hb : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hspan : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hev : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ∧
      differenceStep (prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊) (leastPositive (S n)) = 1 ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ∧
      prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hfill : ∀ h : ℕ, 6 ≤ h → ∀ L R : ℝ, h * a + 6 * (b - a) - 12 * P (23 / 60 - 2 * a) < L →
      R < h * a + (h - 6) * (b - a) + 12 * P (23 / 60 - 2 * a) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, L * n ≤ z → (z : ℝ) ≤ R * n → z ∈ S n) :
    P (23 / 60) ≤ 1 / 12 := by
  set p := P (23 / 60 - 2 * a)
  set w := b - a with hwdef
  have hlim : w ≤ 23 / 60 - 3 * a := by linarith
  have hp₀ : 0 < p := by linarith
  have hpL : 1 / 108 ≤ p := by linarith
  have hpU : p ≤ 1 / 60 := by linarith
  have hwL : 1 / 36 ≤ w := by linarith
  have hwU : w ≤ 1 / 20 := by linarith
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
  have hwindowAt (i j : ℕ) (t : ℝ) (h₀ : E i ≤ t) (h₁ : t - a ≤ E j) :
      P (E i) - P (E j) ≤ windowMass P a t := by
    rw [windowMass]
    linarith only [profile_monotone hP.toIsProfile h₀, profile_monotone hP.toIsProfile h₁]
  have hwindowDonorAt (i : ℕ) (t : ℝ) (h₀ : E i ≤ t) (h₁ : t - a ≤ a) :
      P (E i) - P (E 30) + p ≤ windowMass P a t := by
    rw [windowMass, hzero _ h₁, hbase]
    linarith only [profile_monotone hP.toIsProfile h₀]
  have htriple (u v t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t)
      (hbudget : u + v + t ≤ 1 + 2 * a - b) :
      windowMass P a u + windowMass P a v + windowMass P a t ≤ a := by
    have hy := leastPositive_actualPeriod hP (by linarith)
    let ts : Fin 3 → ℝ := ![u, v, t]
    have hsum : ∑ i, ts i = u + v + t := by simp [ts, Fin.sum_univ_three]
    have h := T7.triple_le_of_donorStep hP h₄₂₀ hy (d := 1) (by decide) (by decide) (by linarith) hb
      (hev.mono fun _ hn => ⟨hn.2.2.1, fun z hz => ⟨(mem_prefixMembers.mp hz).2,
        (Finset.mem_Icc.mp (hn.2.2.2 hz)).2⟩, hn.2.1⟩)
      ts (fun i => by fin_cases i <;> simp [ts, hu, hv, ht])
      (by rw [hsum]; linarith) (by rw [hsum]; linarith)
    simpa [ts, Fin.sum_univ_three] using h
  have hc₀ : 0 ≤ 23 / 60 - 2 * a := by linarith
  have hdouble := donorDouble hP hc₀ hp₀ (d := 1) le_rfl hb hspan
    (hev.mono fun _ hn => ⟨hn.2.2.1, hn.1, hn.2.2.2⟩) (hev.mono fun _ hn => hn.2.1)
  change min (3 * p) (p + w / ((1 : ℕ) : ℝ)) ≤ P (2 * b) - P (2 * a) at hdouble
  simp only [Nat.cast_one, div_one, min_eq_left (show 3 * p ≤ p + w by linarith)] at hdouble
  have hgrowth (i j : ℕ) (hlo : E j ≤ 2 * a) (hhi : min (23 / 60) (2 * b) ≤ E i) :
      3 * p - max 0 (2 * b - 23 / 60) ≤ P (E i) - P (E j) := by
    have hbottom := profile_monotone hP.toIsProfile hlo
    have htop := profile_monotone hP.toIsProfile hhi
    have hshell := profile_sub_le hP.toIsProfile (min_le_right (23 / 60) (2 * b))
    rcases le_total (2 * b) (23 / 60) with h | h
    · rw [max_eq_left (by linarith)]
      rw [min_eq_right h] at htop hshell
      linarith only [hdouble, hbottom, htop]
    · rw [max_eq_right (by linarith)]
      rw [min_eq_left h] at htop hshell
      linarith only [hdouble, hbottom, htop, hshell]
  have hreflect (h i j : ℕ) (hh : 3 ≤ h)
      (hlo : 1 - h * b ≤ E j) (hhi : E i ≤ 1 - h * a) : P (E i) - P (E j) ≤ 3 * w - 6 * p := by
    have h := profile_sub_le_of_stepOne_reflection_affine hP hp₀ hb hspan hev hh
      (by norm_num; linarith only [hw]) (by norm_num; linarith only [hw']) hlo hhi
    norm_num at h ⊢
    exact h
  have hforbid (k h i j : ℕ) (hk : 0 < k) (hh : 6 ≤ h)
      (hlo : 1 - (h * a + (h - 6) * w + 12 * p) ≤ k * E j)
      (hhi : k * E i ≤ 1 - (h * a + 6 * w - 12 * p)) (hu : k * E i ≤ 1) :
      P (E i) ≤ P (E j) := profile_le_of_unitBlock hP (hfill h hh) hk hlo hhi hu
  have hfillTarget (h : ℕ) (hh : 6 ≤ h) (hlo : h * a + 6 * w - 12 * p < 1)
      (hhi : 1 < h * a + (h - 6) * w + 12 * p) : False := by
    obtain ⟨n, hn, hnot⟩ := ((hfill h hh 1 1 hlo hhi).and hP.omits).exists
    exact hnot (hn n (by simp) (by simp))
  -- Box tree.
  rcases le_or_gt a (31 / 270) with hsplit | hsplit
  · rcases le_or_gt p (7 / 540) with hsplit | hsplit
    · rcases le_or_gt w (7 / 180) with hsplit | hsplit
      · rcases le_or_gt a (61 / 540) with hsplit | hsplit
        · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
        · rcases le_or_gt p (1 / 90) with hsplit | hsplit
          · linarith
          · rcases le_or_gt w (1 / 30) with hsplit | hsplit
            · linarith
            · rcases le_or_gt a (41 / 360) with hsplit | hsplit
              · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
              · rcases le_or_gt p (13 / 1080) with hsplit | hsplit
                · rcases le_or_gt w (13 / 360) with hsplit | hsplit
                  · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
                  · rcases le_or_gt a (247 / 2160) with hsplit | hsplit
                    · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (247 / 4320) := by
                        have hc := hpair 15 15 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                      have hr1 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 10) - P (E 24)) ≤ (247 / 2160) := by
                        have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (197 / 300) * a)
                          (by linarith) (by linarith) (by linarith) (by linarith)
                        linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                          hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                          hwindowAt 10 24 ((23 / 60 : ℝ) - (197 / 300) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                      have hr2 : P (E 21) - P (E 10) ≤ (-41 / 1152) := by
                        have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                          (by apply min_le_of_right_le; norm_num [E]; linarith)
                        have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                          exact max_le (by norm_num) (by linarith)
                        linarith
                      have hb0 := hnonneg 21 22 (by decide)
                      have hb1 := hnonneg 22 24 (by decide)
                      have hpcap : p ≤ (13 / 1080) := by linarith
                      have hbound : ((553 / 6912) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination (1 / 2) * hr0 +
                        (1 / 2) * hr1 +
                        (1 / 2) * hr2 +
                        (1 / 2) * hb0 +
                        (1 / 2) * hb1 +
                        1 * hpcap +
                        hbase +
                        hbound
                    · rcases le_or_gt p (5 / 432) with hsplit | hsplit
                      · rcases le_or_gt w (3 / 80) with hsplit | hsplit
                        · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (31 / 540) := by
                            have hc := hpair 10 18 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                          have hr1 : P (E 21) - P (E 10) ≤ (-5 / 144) := by
                            have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr2 : P (E 0) - P (E 18) ≤ (31 / 720) := by
                            have hr := hreflect 5 0 18 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 21 25 (by decide)
                          have hpcap : p ≤ (5 / 432) := by linarith
                          have hbound : ((167 / 2160) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination 1 * hr0 +
                            1 * hr1 +
                            1 * hr2 +
                            1 * hb0 +
                            1 * hpcap +
                            hbase +
                            hbound
                        · rcases le_or_gt a (11 / 96) with hsplit | hsplit
                          · linarith
                          · rcases le_or_gt p (49 / 4320) with hsplit | hsplit
                            · linarith
                            · rcases le_or_gt w (11 / 288) with hsplit | hsplit
                              · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (31 / 540) := by
                                  have hc := hpair 10 18 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                                have hr1 : P (E 21) - P (E 10) ≤ (-5 / 144) := by
                                  have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 18) ≤ (13 / 288) := by
                                  have hr := hreflect 5 0 18 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 25 (by decide)
                                have hpcap : p ≤ (5 / 432) := by linarith
                                have hbound : ((343 / 4320) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (31 / 540) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-5 / 144) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (17 / 360) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (5 / 432) := by linarith
                                have hbound : ((11 / 135) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                      · rcases le_or_gt w (3 / 80) with hsplit | hsplit
                        · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (31 / 540) := by
                            have hc := hpair 15 15 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                          have hr1 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 10) - P (E 24)) ≤ (31 / 270) := by
                            have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (16 / 25) * a)
                              (by linarith) (by linarith) (by linarith) (by linarith)
                            linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                              hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                              hwindowAt 10 24 ((23 / 60 : ℝ) - (16 / 25) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                          have hr2 : P (E 21) - P (E 10) ≤ (-5 / 144) := by
                            have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hb0 := hnonneg 21 24 (by decide)
                          have hpcap : p ≤ (13 / 1080) := by linarith
                          have hbound : ((349 / 4320) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination (1 / 2) * hr0 +
                            (1 / 2) * hr1 +
                            (1 / 2) * hr2 +
                            (1 / 2) * hb0 +
                            1 * hpcap +
                            hbase +
                            hbound
                        · rcases le_or_gt a (11 / 96) with hsplit | hsplit
                          · rcases le_or_gt p (17 / 1440) with hsplit | hsplit
                            · rcases le_or_gt w (11 / 288) with hsplit | hsplit
                              · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (11 / 192) := by
                                  have hc := hpair 10 18 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                                have hr1 : P (E 21) - P (E 10) ≤ (-9 / 256) := by
                                  have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 18) ≤ (17 / 384) := by
                                  have hr := hreflect 5 0 18 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 25 (by decide)
                                have hpcap : p ≤ (17 / 1440) := by linarith
                                have hbound : ((901 / 11520) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (11 / 192) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-9 / 256) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (89 / 1920) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (17 / 1440) := by linarith
                                have hbound : ((185 / 2304) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                            · rcases le_or_gt w (11 / 288) with hsplit | hsplit
                              · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (11 / 192) := by
                                  have hc := hpair 10 18 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                                have hr1 : P (E 21) - P (E 10) ≤ (-17 / 480) := by
                                  have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 18) ≤ (7 / 160) := by
                                  have hr := hreflect 5 0 18 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 25 (by decide)
                                have hpcap : p ≤ (13 / 1080) := by linarith
                                have hbound : ((671 / 8640) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (11 / 192) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-17 / 480) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (11 / 240) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (13 / 1080) := by linarith
                                have hbound : ((689 / 8640) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                          · rcases le_or_gt p (17 / 1440) with hsplit | hsplit
                            · rcases le_or_gt w (11 / 288) with hsplit | hsplit
                              · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (31 / 540) := by
                                  have hc := hpair 10 18 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                                have hr1 : P (E 21) - P (E 10) ≤ (-5 / 144) := by
                                  have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 18) ≤ (13 / 288) := by
                                  have hr := hreflect 5 0 18 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 25 (by decide)
                                have hpcap : p ≤ (17 / 1440) := by linarith
                                have hbound : ((43 / 540) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (31 / 540) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-5 / 144) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (17 / 360) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (17 / 1440) := by linarith
                                have hbound : ((353 / 4320) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                            · rcases le_or_gt w (11 / 288) with hsplit | hsplit
                              · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (31 / 540) := by
                                  have hc := hpair 10 18 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                                have hr1 : P (E 21) - P (E 10) ≤ (-17 / 480) := by
                                  have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 18) ≤ (7 / 160) := by
                                  have hr := hreflect 5 0 18 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 25 (by decide)
                                have hpcap : p ≤ (13 / 1080) := by linarith
                                have hbound : ((7 / 90) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (31 / 540) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-17 / 480) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (11 / 240) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (13 / 1080) := by linarith
                                have hbound : ((23 / 288) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                · rcases le_or_gt w (13 / 360) with hsplit | hsplit
                  · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
                  · rcases le_or_gt a (247 / 2160) with hsplit | hsplit
                    · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (247 / 4320) := by
                        have hc := hpair 15 15 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                      have hr1 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 10) - P (E 24)) ≤ (247 / 2160) := by
                        have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (33 / 50) * a)
                          (by linarith) (by linarith) (by linarith) (by linarith)
                        linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                          hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                          hwindowAt 10 24 ((23 / 60 : ℝ) - (33 / 50) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                      have hr2 : P (E 21) - P (E 10) ≤ (-13 / 360) := by
                        have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                          (by apply min_le_of_right_le; norm_num [E]; linarith)
                        have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                          exact max_le (by norm_num) (by linarith)
                        linarith
                      have hb0 := hnonneg 21 24 (by decide)
                      have hpcap : p ≤ (7 / 540) := by linarith
                      have hbound : ((697 / 8640) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination (1 / 2) * hr0 +
                        (1 / 2) * hr1 +
                        (1 / 2) * hr2 +
                        (1 / 2) * hb0 +
                        1 * hpcap +
                        hbase +
                        hbound
                    · rcases le_or_gt p (1 / 80) with hsplit | hsplit
                      · rcases le_or_gt w (3 / 80) with hsplit | hsplit
                        · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
                        · rcases le_or_gt a (11 / 96) with hsplit | hsplit
                          · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (11 / 192) := by
                              have hc := hpair 0 28 (by norm_num [E])
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                            have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (11 / 192) := by
                              have hc := hpair 15 15 (by norm_num [E]; linarith)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                            have hr2 : P (E 0) - P (E 18) ≤ (2 / 45) := by
                              have hr := hreflect 5 0 18 (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith
                            have hb0 : P (E 18) - P (E 21) ≤ (11 / 480) := by
                              have hb := hwidth 18 21 (by decide)
                              norm_num at hb
                              linarith
                            have hb1 := hforbid 1 6 21 28 (by decide) (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            have hpcap : p ≤ (1 / 80) := by linarith
                            have hbound : ((191 / 2304) : ℝ) ≤ 1 / 12 := by norm_num
                            linear_combination (1 / 2) * hr0 +
                              (1 / 4) * hr1 +
                              (1 / 2) * hr2 +
                              (1 / 2) * hb0 +
                              (1 / 2) * hb1 +
                              (1 / 2) * hpcap +
                              hbase +
                              hbound
                          · rcases le_or_gt p (53 / 4320) with hsplit | hsplit
                            · rcases le_or_gt w (11 / 288) with hsplit | hsplit
                              · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (31 / 540) := by
                                  have hc := hpair 10 18 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                                have hr1 : P (E 21) - P (E 10) ≤ (-13 / 360) := by
                                  have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 18) ≤ (61 / 1440) := by
                                  have hr := hreflect 5 0 18 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 25 (by decide)
                                have hpcap : p ≤ (53 / 4320) := by linarith
                                have hbound : ((41 / 540) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (31 / 540) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-13 / 360) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (2 / 45) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (53 / 4320) := by linarith
                                have hbound : ((337 / 4320) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                            · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (31 / 540) := by
                                have hc := hpair 0 28 (by norm_num [E])
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                              have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (31 / 540) := by
                                have hc := hpair 15 15 (by norm_num [E]; linarith)
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                              have hr2 : P (E 0) - P (E 18) ≤ (31 / 720) := by
                                have hr := hreflect 5 0 18 (by decide)
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith
                              have hb0 : P (E 18) - P (E 21) ≤ (31 / 1350) := by
                                have hb := hwidth 18 21 (by decide)
                                norm_num at hb
                                linarith
                              have hb1 := hforbid 1 6 21 28 (by decide) (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              have hpcap : p ≤ (1 / 80) := by linarith
                              have hbound : ((889 / 10800) : ℝ) ≤ 1 / 12 := by norm_num
                              linear_combination (1 / 2) * hr0 +
                                (1 / 4) * hr1 +
                                (1 / 2) * hr2 +
                                (1 / 2) * hb0 +
                                (1 / 2) * hb1 +
                                (1 / 2) * hpcap +
                                hbase +
                                hbound
                      · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (31 / 540) := by
                          have hc := hpair 0 28 (by norm_num [E])
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                        have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (31 / 540) := by
                          have hc := hpair 15 15 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                        have hr2 : P (E 0) - P (E 18) ≤ (1 / 24) := by
                          have hr := hreflect 5 0 18 (by decide)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith
                        have hb0 : P (E 18) - P (E 21) ≤ (31 / 1350) := by
                          have hb := hwidth 18 21 (by decide)
                          norm_num at hb
                          linarith
                        have hb1 := hforbid 1 6 21 28 (by decide) (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        have hpcap : p ≤ (7 / 540) := by linarith
                        have hbound : ((221 / 2700) : ℝ) ≤ 1 / 12 := by norm_num
                        linear_combination (1 / 2) * hr0 +
                          (1 / 4) * hr1 +
                          (1 / 2) * hr2 +
                          (1 / 2) * hb0 +
                          (1 / 2) * hb1 +
                          (1 / 2) * hpcap +
                          hbase +
                          hbound
      · rcases le_or_gt a (61 / 540) with hsplit | hsplit
        · rcases le_or_gt p (1 / 90) with hsplit | hsplit
          · linarith
          · rcases le_or_gt w (2 / 45) with hsplit | hsplit
            · rcases le_or_gt a (121 / 1080) with hsplit | hsplit
              · linarith
              · rcases le_or_gt p (13 / 1080) with hsplit | hsplit
                · linarith
                · rcases le_or_gt w (1 / 24) with hsplit | hsplit
                  · rcases le_or_gt a (9 / 80) with hsplit | hsplit
                    · linarith
                    · rcases le_or_gt p (1 / 80) with hsplit | hsplit
                      · linarith
                      · rcases le_or_gt w (29 / 720) with hsplit | hsplit
                        · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
                        · rcases le_or_gt a (487 / 4320) with hsplit | hsplit
                          · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
                          · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (61 / 1080) := by
                              have hc := hpair 9 19 (by norm_num [E]; linarith)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                            have hr1 : P (E 22) - P (E 9) ≤ (-11 / 288) := by
                              have hg := hgrowth 9 22 (by norm_num [E]; linarith)
                                (by apply min_le_of_right_le; norm_num [E]; linarith)
                              have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                exact max_le (by norm_num) (by linarith)
                              linarith
                            have hr2 : P (E 0) - P (E 19) ≤ (7 / 144) := by
                              have hr := hreflect 5 0 19 (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith
                            have hb0 := hnonneg 22 24 (by decide)
                            have hpcap : p ≤ (7 / 540) := by linarith
                            have hbound : ((23 / 288) : ℝ) ≤ 1 / 12 := by norm_num
                            linear_combination 1 * hr0 +
                              1 * hr1 +
                              1 * hr2 +
                              1 * hb0 +
                              1 * hpcap +
                              hbase +
                              hbound
                  · rcases le_or_gt a (9 / 80) with hsplit | hsplit
                    · linarith
                    · rcases le_or_gt p (1 / 80) with hsplit | hsplit
                      · linarith
                      · rcases le_or_gt w (31 / 720) with hsplit | hsplit
                        · rcases le_or_gt a (487 / 4320) with hsplit | hsplit
                          · have hr0 : (P (E 9) - P (E 24)) + (P (E 20) - P (E 30)) ≤ (487 / 8640) := by
                              have hc := hpair 9 20 (by norm_num [E]; linarith)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith [hwindow 9 24 (by decide), hwindow 20 30 (by decide)]
                            have hr1 : P (E 22) - P (E 9) ≤ (-89 / 2304) := by
                              have hg := hgrowth 9 22 (by norm_num [E]; linarith)
                                (by apply min_le_of_right_le; norm_num [E]; linarith)
                              have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                exact max_le (by norm_num) (by linarith)
                              linarith
                            have hr2 : P (E 0) - P (E 20) ≤ (299 / 5760) := by
                              have hr := hreflect 5 0 20 (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith
                            have hb0 := hnonneg 22 24 (by decide)
                            have hpcap : p ≤ (7 / 540) := by linarith
                            have hbound : ((571 / 6912) : ℝ) ≤ 1 / 12 := by norm_num
                            linear_combination 1 * hr0 +
                              1 * hr1 +
                              1 * hr2 +
                              1 * hb0 +
                              1 * hpcap +
                              hbase +
                              hbound
                          · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (61 / 1080) := by
                              have hc := hpair 0 28 (by norm_num [E])
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                            have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (61 / 1080) := by
                              have hc := hpair 15 15 (by norm_num [E]; linarith)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                            have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 11) - P (E 25)) ≤ (61 / 540) := by
                              have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (107 / 150) * a)
                                (by linarith) (by linarith) (by linarith) (by linarith)
                              linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                                hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                                hwindowAt 11 25 ((23 / 60 : ℝ) - (107 / 150) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                            have hr3 : (P (E 7) - P (E 22)) + (P (E 7) - P (E 22)) + (P (E 0) - P (E 11)) ≤ (61 / 540) := by
                              have hc := htriple ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (-11 / 50) * a)
                                (by linarith) (by linarith) (by linarith) (by linarith)
                              linarith [hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                                hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                                hwindowAt 0 11 ((23 / 60 : ℝ) - (-11 / 50) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                            have hr4 : P (E 22) - P (E 9) ≤ (-11 / 288) := by
                              have hg := hgrowth 9 22 (by norm_num [E]; linarith)
                                (by apply min_le_of_right_le; norm_num [E]; linarith)
                              have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                exact max_le (by norm_num) (by linarith)
                              linarith
                            have hb0 := hnonneg 7 9 (by decide)
                            have hb1 := hforbid 1 6 25 28 (by decide) (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            have hpcap : p ≤ (7 / 540) := by linarith
                            have hbound : ((89 / 1080) : ℝ) ≤ 1 / 12 := by norm_num
                            linear_combination (1 / 4) * hr0 +
                              (3 / 8) * hr1 +
                              (1 / 4) * hr2 +
                              (1 / 4) * hr3 +
                              (1 / 2) * hr4 +
                              (1 / 2) * hb0 +
                              (1 / 4) * hb1 +
                              (3 / 4) * hpcap +
                              hbase +
                              hbound
                        · have hr0 : (P (E 7) - P (E 22)) + (P (E 24) - P (E 30) + p) ≤ (61 / 1080) := by
                            have hc := hpair 7 24 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 7 22 (by decide), hwindowDonor 24 (by norm_num [E]; linarith)]
                          have hr1 : (P (E 8) - P (E 23)) + (P (E 22) - P (E 30) + p) ≤ (61 / 1080) := by
                            have hc := hpair 8 22 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 8 23 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
                          have hr2 : (P (E 9) - P (E 24)) + (P (E 23) - P (E 30) + p) ≤ (61 / 1080) := by
                            have hc := hpair 9 23 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 9 24 (by decide), hwindowDonor 23 (by norm_num [E]; linarith)]
                          have hr3 : P (E 22) - P (E 9) ≤ (-11 / 288) := by
                            have hg := hgrowth 9 22 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr4 : P (E 0) - P (E 21) ≤ (41 / 720) := by
                            have hr := hreflect 5 0 21 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 7 8 (by decide)
                          have hb1 := hnonneg 8 9 (by decide)
                          have hb2 := hnonneg 9 21 (by decide)
                          have hb3 : P (E 21) - P (E 22) ≤ (61 / 8100) := by
                            have hb := hwidth 21 22 (by decide)
                            norm_num at hb
                            linarith
                          have hb4 := hnonneg 22 24 (by decide)
                          have hb5 := hnonneg 24 28 (by decide)
                          have hb6 := hnonneg 28 30 (by decide)
                          have hbound : ((670375000793 / 8100000000000) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination (166666667 / 500000000) * hr0 +
                            (166666667 / 500000000) * hr1 +
                            (166666667 / 500000000) * hr2 +
                            1 * hr3 +
                            1 * hr4 +
                            (166666667 / 500000000) * hb0 +
                            (166666667 / 250000000) * hb1 +
                            (1 / 500000000) * hb2 +
                            (499999999 / 500000000) * hb3 +
                            (1 / 500000000) * hb4 +
                            (1 / 500000000) * hb5 +
                            (1 / 500000000) * hb6 +
                            (1 / 500000000) * hp₀.le +
                            hbase +
                            hbound
            · have hr0 : (P (E 8) - P (E 23)) + (P (E 22) - P (E 30) + p) ≤ (61 / 1080) := by
                have hc := hpair 8 22 (by norm_num [E]; linarith)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith [hwindow 8 23 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
              have hr1 : P (E 22) - P (E 8) ≤ (-11 / 288) := by
                have hg := hgrowth 8 22 (by norm_num [E]; linarith)
                  (by apply min_le_of_right_le; norm_num [E]; linarith)
                have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                  exact max_le (by norm_num) (by linarith)
                linarith
              have hr2 : P (E 0) - P (E 22) ≤ (53 / 900) := by
                have hr := hreflect 5 0 22 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hb0 := hnonneg 22 23 (by decide)
              have hbound : ((1667 / 21600) : ℝ) ≤ 1 / 12 := by norm_num
              linear_combination 1 * hr0 +
                1 * hr1 +
                1 * hr2 +
                1 * hb0 +
                hbase +
                hbound
        · rcases le_or_gt p (1 / 90) with hsplit | hsplit
          · linarith
          · rcases le_or_gt w (2 / 45) with hsplit | hsplit
            · rcases le_or_gt a (41 / 360) with hsplit | hsplit
              · rcases le_or_gt p (13 / 1080) with hsplit | hsplit
                · linarith
                · rcases le_or_gt w (1 / 24) with hsplit | hsplit
                  · rcases le_or_gt a (49 / 432) with hsplit | hsplit
                    · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (49 / 864) := by
                        have hc := hpair 0 28 (by norm_num [E])
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                      have hr1 : (P (E 13) - P (E 28)) + (P (E 15) - P (E 30)) ≤ (49 / 864) := by
                        have hc := hpair 13 15 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 13 28 (by decide), hwindow 15 30 (by decide)]
                      have hr2 : (P (E 6) - P (E 21)) + (P (E 6) - P (E 21)) + (P (E 0) - P (E 13)) ≤ (49 / 432) := by
                        have hc := htriple ((23 / 60 : ℝ) - (2 / 5) * a) ((23 / 60 : ℝ) - (2 / 5) * a) ((23 / 60 : ℝ) - (-61 / 600) * a)
                          (by linarith) (by linarith) (by linarith) (by linarith)
                        linarith [hwindowAt 6 21 ((23 / 60 : ℝ) - (2 / 5) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                          hwindowAt 6 21 ((23 / 60 : ℝ) - (2 / 5) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                          hwindowAt 0 13 ((23 / 60 : ℝ) - (-61 / 600) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                      have hr3 : P (E 21) - P (E 9) ≤ (-43 / 1152) := by
                        have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                          (by apply min_le_of_right_le; norm_num [E]; linarith)
                        have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                          exact max_le (by norm_num) (by linarith)
                        linarith
                      have hb0 := hnonneg 6 9 (by decide)
                      have hpcap : p ≤ (7 / 540) := by linarith
                      have hbound : ((1427 / 17280) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination (1 / 2) * hr0 +
                        (1 / 2) * hr1 +
                        (1 / 2) * hr2 +
                        1 * hr3 +
                        1 * hb0 +
                        (1 / 2) * hpcap +
                        hbase +
                        hbound
                    · rcases le_or_gt p (1 / 80) with hsplit | hsplit
                      · rcases le_or_gt w (29 / 720) with hsplit | hsplit
                        · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (41 / 720) := by
                            have hc := hpair 9 19 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                          have hr1 : P (E 21) - P (E 9) ≤ (-7 / 192) := by
                            have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr2 : P (E 0) - P (E 19) ≤ (23 / 480) := by
                            have hr := hreflect 5 0 19 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 21 22 (by decide)
                          have hb1 := hnonneg 22 24 (by decide)
                          have hpcap : p ≤ (1 / 80) := by linarith
                          have hbound : ((233 / 2880) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination 1 * hr0 +
                            1 * hr1 +
                            1 * hr2 +
                            1 * hb0 +
                            1 * hb1 +
                            1 * hpcap +
                            hbase +
                            hbound
                        · have hr0 : (P (E 6) - P (E 21)) + (P (E 23) - P (E 30) + p) ≤ (41 / 720) := by
                            have hc := hpair 6 23 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 6 21 (by decide), hwindowDonor 23 (by norm_num [E]; linarith)]
                          have hr1 : (P (E 8) - P (E 23)) + (P (E 21) - P (E 30) + p) ≤ (41 / 720) := by
                            have hc := hpair 8 21 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 8 23 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                          have hr2 : P (E 21) - P (E 9) ≤ (-7 / 192) := by
                            have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr3 : P (E 0) - P (E 20) ≤ (5 / 96) := by
                            have hr := hreflect 5 0 20 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 6 8 (by decide)
                          have hb1 := hnonneg 8 9 (by decide)
                          have hb2 : P (E 20) - P (E 21) ≤ (41 / 5400) := by
                            have hb := hwidth 20 21 (by decide)
                            norm_num at hb
                            linarith
                          have hbound : ((3463 / 43200) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination (1 / 2) * hr0 +
                            (1 / 2) * hr1 +
                            1 * hr2 +
                            1 * hr3 +
                            (1 / 2) * hb0 +
                            1 * hb1 +
                            1 * hb2 +
                            hbase +
                            hbound
                      · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (41 / 720) := by
                          have hc := hpair 0 28 (by norm_num [E])
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                        have hr1 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (41 / 720) := by
                          have hc := hpair 9 19 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                        have hr2 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (41 / 720) := by
                          have hc := hpair 15 15 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                        have hr3 : P (E 21) - P (E 9) ≤ (-3 / 80) := by
                          have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                            (by apply min_le_of_right_le; norm_num [E]; linarith)
                          have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                            exact max_le (by norm_num) (by linarith)
                          linarith
                        have hr4 : P (E 0) - P (E 19) ≤ (1 / 20) := by
                          have hr := hreflect 5 0 19 (by decide)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith
                        have hb0 := hnonneg 0 19 (by decide)
                        have hb1 : P (E 19) - P (E 21) ≤ (41 / 2700) := by
                          have hb := hwidth 19 21 (by decide)
                          norm_num at hb
                          linarith
                        have hb2 := hnonneg 21 22 (by decide)
                        have hb3 := hnonneg 22 24 (by decide)
                        have hb4 := hforbid 1 6 24 28 (by decide) (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        have hb5 := hnonneg 28 30 (by decide)
                        have hpcap : p ≤ (7 / 540) := by linarith
                        have hbound : ((885500000623 / 10800000000000) : ℝ) ≤ 1 / 12 := by norm_num
                        linear_combination (166666667 / 500000000) * hr0 +
                          (166666667 / 500000000) * hr1 +
                          (166666667 / 1000000000) * hr2 +
                          (166666667 / 500000000) * hr3 +
                          (666666667 / 1000000000) * hr4 +
                          (1 / 1000000000) * hb0 +
                          (83333333 / 250000000) * hb1 +
                          (1 / 500000000) * hb2 +
                          (1 / 500000000) * hb3 +
                          (83333333 / 250000000) * hb4 +
                          (1 / 500000000) * hb5 +
                          (333333333 / 500000000) * hpcap +
                          hbase +
                          hbound
                  · rcases le_or_gt a (49 / 432) with hsplit | hsplit
                    · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (49 / 864) := by
                        have hc := hpair 0 28 (by norm_num [E])
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                      have hr1 : (P (E 9) - P (E 24)) + (P (E 21) - P (E 30) + p) ≤ (49 / 864) := by
                        have hc := hpair 9 21 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 9 24 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                      have hr2 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (49 / 864) := by
                        have hc := hpair 15 15 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                      have hr3 : P (E 21) - P (E 9) ≤ (-43 / 1152) := by
                        have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                          (by apply min_le_of_right_le; norm_num [E]; linarith)
                        have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                          exact max_le (by norm_num) (by linarith)
                        linarith
                      have hr4 : P (E 0) - P (E 20) ≤ (41 / 720) := by
                        have hr := hreflect 5 0 20 (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith
                      have hb0 := hnonneg 0 20 (by decide)
                      have hb1 : P (E 20) - P (E 21) ≤ (49 / 6480) := by
                        have hb := hwidth 20 21 (by decide)
                        norm_num at hb
                        linarith
                      have hb2 := hnonneg 21 24 (by decide)
                      have hb3 := hforbid 1 6 24 28 (by decide) (by decide)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      have hb4 := hnonneg 28 30 (by decide)
                      have hpcap : p ≤ (7 / 540) := by linarith
                      have hbound : ((15771604951 / 192000000000) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination (166666667 / 500000000) * hr0 +
                        (166666667 / 500000000) * hr1 +
                        (166666667 / 1000000000) * hr2 +
                        (166666667 / 500000000) * hr3 +
                        (666666667 / 1000000000) * hr4 +
                        (1 / 1000000000) * hb0 +
                        (333333333 / 500000000) * hb1 +
                        (1 / 500000000) * hb2 +
                        (83333333 / 250000000) * hb3 +
                        (1 / 500000000) * hb4 +
                        (83333333 / 250000000) * hpcap +
                        hbase +
                        hbound
                    · have hr0 : (P (E 7) - P (E 22)) + (P (E 21) - P (E 30) + p) ≤ (41 / 720) := by
                        have hc := hpair 7 21 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 7 22 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                      have hr1 : P (E 21) - P (E 9) ≤ (-7 / 192) := by
                        have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                          (by apply min_le_of_right_le; norm_num [E]; linarith)
                        have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                          exact max_le (by norm_num) (by linarith)
                        linarith
                      have hr2 : P (E 0) - P (E 21) ≤ (157 / 2880) := by
                        have hr := hreflect 5 0 21 (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith
                      have hb0 := hnonneg 7 9 (by decide)
                      have hb1 := hnonneg 21 22 (by decide)
                      have hbound : ((3 / 40) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination 1 * hr0 +
                        1 * hr1 +
                        1 * hr2 +
                        1 * hb0 +
                        1 * hb1 +
                        hbase +
                        hbound
              · rcases le_or_gt p (13 / 1080) with hsplit | hsplit
                · rcases le_or_gt w (1 / 24) with hsplit | hsplit
                  · rcases le_or_gt a (247 / 2160) with hsplit | hsplit
                    · rcases le_or_gt p (5 / 432) with hsplit | hsplit
                      · linarith
                      · rcases le_or_gt w (29 / 720) with hsplit | hsplit
                        · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (247 / 4320) := by
                            have hc := hpair 9 19 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                          have hr1 : P (E 21) - P (E 9) ≤ (-41 / 1152) := by
                            have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr2 : P (E 0) - P (E 19) ≤ (143 / 2880) := by
                            have hr := hreflect 5 0 19 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 21 23 (by decide)
                          have hb1 := hnonneg 23 24 (by decide)
                          have hpcap : p ≤ (13 / 1080) := by linarith
                          have hbound : ((1439 / 17280) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination 1 * hr0 +
                            1 * hr1 +
                            1 * hr2 +
                            1 * hb0 +
                            1 * hb1 +
                            1 * hpcap +
                            hbase +
                            hbound
                        · have hr0 : (P (E 6) - P (E 21)) + (P (E 22) - P (E 30) + p) ≤ (247 / 4320) := by
                            have hc := hpair 6 22 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 6 21 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
                          have hr1 : (P (E 7) - P (E 22)) + (P (E 23) - P (E 30) + p) ≤ (247 / 4320) := by
                            have hc := hpair 7 23 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 7 22 (by decide), hwindowDonor 23 (by norm_num [E]; linarith)]
                          have hr2 : (P (E 8) - P (E 23)) + (P (E 21) - P (E 30) + p) ≤ (247 / 4320) := by
                            have hc := hpair 8 21 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 8 23 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                          have hr3 : P (E 21) - P (E 9) ≤ (-41 / 1152) := by
                            have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr4 : P (E 0) - P (E 20) ≤ (23 / 450) := by
                            have hr := hreflect 5 0 20 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 6 7 (by decide)
                          have hb1 := hnonneg 7 8 (by decide)
                          have hb2 := hnonneg 8 9 (by decide)
                          have hb3 := hnonneg 9 20 (by decide)
                          have hb4 : P (E 20) - P (E 21) ≤ (247 / 32400) := by
                            have hb := hwidth 20 21 (by decide)
                            norm_num at hb
                            linarith
                          have hb5 := hnonneg 21 23 (by decide)
                          have hb6 := hnonneg 23 27 (by decide)
                          have hb7 := hnonneg 27 30 (by decide)
                          have hbound : ((2602375003211 / 32400000000000) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination (166666667 / 500000000) * hr0 +
                            (166666667 / 500000000) * hr1 +
                            (166666667 / 500000000) * hr2 +
                            1 * hr3 +
                            1 * hr4 +
                            (166666667 / 500000000) * hb0 +
                            (166666667 / 250000000) * hb1 +
                            (500000001 / 500000000) * hb2 +
                            (1 / 500000000) * hb3 +
                            (499999999 / 500000000) * hb4 +
                            (1 / 500000000) * hb5 +
                            (1 / 500000000) * hb6 +
                            (1 / 500000000) * hb7 +
                            (1 / 500000000) * hp₀.le +
                            hbase +
                            hbound
                    · rcases le_or_gt p (5 / 432) with hsplit | hsplit
                      · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (31 / 540) := by
                          have hc := hpair 9 19 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                        have hr1 : P (E 21) - P (E 9) ≤ (-5 / 144) := by
                          have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                            (by apply min_le_of_right_le; norm_num [E]; linarith)
                          have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                            exact max_le (by norm_num) (by linarith)
                          linarith
                        have hr2 : P (E 0) - P (E 19) ≤ (17 / 360) := by
                          have hr := hreflect 5 0 19 (by decide)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith
                        have hb0 := hnonneg 21 22 (by decide)
                        have hb1 := hnonneg 22 24 (by decide)
                        have hpcap : p ≤ (5 / 432) := by linarith
                        have hbound : ((11 / 135) : ℝ) ≤ 1 / 12 := by norm_num
                        linear_combination 1 * hr0 +
                          1 * hr1 +
                          1 * hr2 +
                          1 * hb0 +
                          1 * hb1 +
                          1 * hpcap +
                          hbase +
                          hbound
                      · rcases le_or_gt w (29 / 720) with hsplit | hsplit
                        · rcases le_or_gt a (11 / 96) with hsplit | hsplit
                          · rcases le_or_gt p (17 / 1440) with hsplit | hsplit
                            · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (11 / 192) := by
                                have hc := hpair 9 19 (by norm_num [E]; linarith)
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                              have hr1 : P (E 21) - P (E 9) ≤ (-9 / 256) := by
                                have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                  (by apply min_le_of_right_le; norm_num [E]; linarith)
                                have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                  exact max_le (by norm_num) (by linarith)
                                linarith
                              have hr2 : P (E 0) - P (E 19) ≤ (59 / 1200) := by
                                have hr := hreflect 5 0 19 (by decide)
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith
                              have hb0 := hnonneg 21 23 (by decide)
                              have hb1 := hnonneg 23 24 (by decide)
                              have hpcap : p ≤ (17 / 1440) := by linarith
                              have hbound : ((4787 / 57600) : ℝ) ≤ 1 / 12 := by norm_num
                              linear_combination 1 * hr0 +
                                1 * hr1 +
                                1 * hr2 +
                                1 * hb0 +
                                1 * hb1 +
                                1 * hpcap +
                                hbase +
                                hbound
                            · rcases le_or_gt w (19 / 480) with hsplit | hsplit
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (11 / 192) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-17 / 480) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (23 / 480) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (13 / 1080) := by linarith
                                have hbound : ((707 / 8640) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 21) - P (E 30) + p) ≤ (11 / 192) := by
                                  have hc := hpair 9 21 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-17 / 480) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 20) ≤ (143 / 2880) := by
                                  have hr := hreflect 5 0 20 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 : P (E 20) - P (E 21) ≤ (11 / 1440) := by
                                  have hb := hwidth 20 21 (by decide)
                                  norm_num at hb
                                  linarith
                                have hb1 := hnonneg 21 23 (by decide)
                                have hb2 := hnonneg 23 24 (by decide)
                                have hbound : ((19 / 240) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hb2 +
                                  hbase +
                                  hbound
                          · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (31 / 540) := by
                              have hc := hpair 9 19 (by norm_num [E]; linarith)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                            have hr1 : P (E 21) - P (E 9) ≤ (-5 / 144) := by
                              have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                (by apply min_le_of_right_le; norm_num [E]; linarith)
                              have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                exact max_le (by norm_num) (by linarith)
                              linarith
                            have hr2 : P (E 0) - P (E 19) ≤ (31 / 640) := by
                              have hr := hreflect 5 0 19 (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith
                            have hb0 := hnonneg 21 22 (by decide)
                            have hb1 := hnonneg 22 24 (by decide)
                            have hpcap : p ≤ (13 / 1080) := by linarith
                            have hbound : ((479 / 5760) : ℝ) ≤ 1 / 12 := by norm_num
                            linear_combination 1 * hr0 +
                              1 * hr1 +
                              1 * hr2 +
                              1 * hb0 +
                              1 * hb1 +
                              1 * hpcap +
                              hbase +
                              hbound
                        · have hr0 : (P (E 6) - P (E 21)) + (P (E 23) - P (E 30) + p) ≤ (31 / 540) := by
                            have hc := hpair 6 23 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 6 21 (by decide), hwindowDonor 23 (by norm_num [E]; linarith)]
                          have hr1 : (P (E 7) - P (E 22)) + (P (E 21) - P (E 30) + p) ≤ (31 / 540) := by
                            have hc := hpair 7 21 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 7 22 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                          have hr2 : (P (E 8) - P (E 23)) + (P (E 22) - P (E 30) + p) ≤ (31 / 540) := by
                            have hc := hpair 8 22 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 8 23 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
                          have hr3 : P (E 21) - P (E 9) ≤ (-41 / 1152) := by
                            have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr4 : P (E 0) - P (E 20) ≤ (143 / 2880) := by
                            have hr := hreflect 5 0 20 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 6 7 (by decide)
                          have hb1 := hnonneg 7 8 (by decide)
                          have hb2 := hnonneg 8 9 (by decide)
                          have hb3 := hnonneg 9 20 (by decide)
                          have hb4 : P (E 20) - P (E 21) ≤ (31 / 4050) := by
                            have hb := hwidth 20 21 (by decide)
                            norm_num at hb
                            linarith
                          have hb5 := hnonneg 21 23 (by decide)
                          have hb6 := hnonneg 23 27 (by decide)
                          have hb7 := hnonneg 27 30 (by decide)
                          have hbound : ((320453125403 / 4050000000000) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination (166666667 / 500000000) * hr0 +
                            (166666667 / 500000000) * hr1 +
                            (166666667 / 500000000) * hr2 +
                            1 * hr3 +
                            1 * hr4 +
                            (166666667 / 500000000) * hb0 +
                            (166666667 / 250000000) * hb1 +
                            (500000001 / 500000000) * hb2 +
                            (1 / 500000000) * hb3 +
                            (499999999 / 500000000) * hb4 +
                            (1 / 500000000) * hb5 +
                            (1 / 500000000) * hb6 +
                            (1 / 500000000) * hb7 +
                            (1 / 500000000) * hp₀.le +
                            hbase +
                            hbound
                  · linarith
                · rcases le_or_gt w (1 / 24) with hsplit | hsplit
                  · rcases le_or_gt a (247 / 2160) with hsplit | hsplit
                    · rcases le_or_gt p (1 / 80) with hsplit | hsplit
                      · rcases le_or_gt w (29 / 720) with hsplit | hsplit
                        · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (247 / 4320) := by
                            have hc := hpair 9 19 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                          have hr1 : P (E 21) - P (E 9) ≤ (-13 / 360) := by
                            have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr2 : P (E 0) - P (E 19) ≤ (7 / 144) := by
                            have hr := hreflect 5 0 19 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 21 22 (by decide)
                          have hb1 := hnonneg 22 24 (by decide)
                          have hpcap : p ≤ (1 / 80) := by linarith
                          have hbound : ((71 / 864) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination 1 * hr0 +
                            1 * hr1 +
                            1 * hr2 +
                            1 * hb0 +
                            1 * hb1 +
                            1 * hpcap +
                            hbase +
                            hbound
                        · have hr0 : (P (E 8) - P (E 23)) + (P (E 22) - P (E 30) + p) ≤ (247 / 4320) := by
                            have hc := hpair 8 22 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 8 23 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
                          have hr1 : P (E 21) - P (E 9) ≤ (-13 / 360) := by
                            have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr2 : P (E 0) - P (E 20) ≤ (5 / 96) := by
                            have hr := hreflect 5 0 20 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 8 9 (by decide)
                          have hb1 : P (E 20) - P (E 21) ≤ (247 / 32400) := by
                            have hb := hwidth 20 21 (by decide)
                            norm_num at hb
                            linarith
                          have hb2 := hnonneg 22 23 (by decide)
                          have hbound : ((2617 / 32400) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination 1 * hr0 +
                            1 * hr1 +
                            1 * hr2 +
                            1 * hb0 +
                            1 * hb1 +
                            1 * hb2 +
                            hbase +
                            hbound
                      · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (247 / 4320) := by
                          have hc := hpair 0 28 (by norm_num [E])
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                        have hr1 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (247 / 4320) := by
                          have hc := hpair 9 19 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                        have hr2 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (247 / 4320) := by
                          have hc := hpair 15 15 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                        have hr3 : P (E 21) - P (E 9) ≤ (-3 / 80) := by
                          have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                            (by apply min_le_of_right_le; norm_num [E]; linarith)
                          have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                            exact max_le (by norm_num) (by linarith)
                          linarith
                        have hr4 : P (E 0) - P (E 19) ≤ (1 / 20) := by
                          have hr := hreflect 5 0 19 (by decide)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith
                        have hb0 := hnonneg 0 19 (by decide)
                        have hb1 : P (E 19) - P (E 21) ≤ (247 / 16200) := by
                          have hb := hwidth 19 21 (by decide)
                          norm_num at hb
                          linarith
                        have hb2 := hnonneg 21 22 (by decide)
                        have hb3 := hnonneg 22 24 (by decide)
                        have hb4 := hforbid 1 6 24 28 (by decide) (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        have hb5 := hnonneg 28 30 (by decide)
                        have hpcap : p ≤ (7 / 540) := by linarith
                        have hbound : ((5326833337091 / 64800000000000) : ℝ) ≤ 1 / 12 := by norm_num
                        linear_combination (166666667 / 500000000) * hr0 +
                          (166666667 / 500000000) * hr1 +
                          (166666667 / 1000000000) * hr2 +
                          (166666667 / 500000000) * hr3 +
                          (666666667 / 1000000000) * hr4 +
                          (1 / 1000000000) * hb0 +
                          (83333333 / 250000000) * hb1 +
                          (1 / 500000000) * hb2 +
                          (1 / 500000000) * hb3 +
                          (83333333 / 250000000) * hb4 +
                          (1 / 500000000) * hb5 +
                          (333333333 / 500000000) * hpcap +
                          hbase +
                          hbound
                    · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (31 / 540) := by
                        have hc := hpair 0 28 (by norm_num [E])
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                      have hr1 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (31 / 540) := by
                        have hc := hpair 9 19 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                      have hr2 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (31 / 540) := by
                        have hc := hpair 15 15 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                      have hr3 : P (E 21) - P (E 9) ≤ (-13 / 360) := by
                        have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                          (by apply min_le_of_right_le; norm_num [E]; linarith)
                        have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                          exact max_le (by norm_num) (by linarith)
                        linarith
                      have hr4 : P (E 0) - P (E 19) ≤ (7 / 144) := by
                        have hr := hreflect 5 0 19 (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith
                      have hb0 := hnonneg 0 19 (by decide)
                      have hb1 : P (E 19) - P (E 21) ≤ (31 / 2025) := by
                        have hb := hwidth 19 21 (by decide)
                        norm_num at hb
                        linarith
                      have hb2 := hnonneg 21 22 (by decide)
                      have hb3 := hnonneg 22 24 (by decide)
                      have hb4 := hforbid 1 6 24 28 (by decide) (by decide)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      have hb5 := hnonneg 28 30 (by decide)
                      have hpcap : p ≤ (7 / 540) := by linarith
                      have hbound : ((2655333335237 / 32400000000000) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination (166666667 / 500000000) * hr0 +
                        (166666667 / 500000000) * hr1 +
                        (166666667 / 1000000000) * hr2 +
                        (166666667 / 500000000) * hr3 +
                        (666666667 / 1000000000) * hr4 +
                        (1 / 1000000000) * hb0 +
                        (83333333 / 250000000) * hb1 +
                        (1 / 500000000) * hb2 +
                        (1 / 500000000) * hb3 +
                        (83333333 / 250000000) * hb4 +
                        (1 / 500000000) * hb5 +
                        (333333333 / 500000000) * hpcap +
                        hbase +
                        hbound
                  · have hr0 : (P (E 9) - P (E 24)) + (P (E 23) - P (E 30) + p) ≤ (31 / 540) := by
                      have hc := hpair 9 23 (by norm_num [E]; linarith)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith [hwindow 9 24 (by decide), hwindowDonor 23 (by norm_num [E]; linarith)]
                    have hr1 : P (E 21) - P (E 9) ≤ (-7 / 192) := by
                      have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                        (by apply min_le_of_right_le; norm_num [E]; linarith)
                      have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                        exact max_le (by norm_num) (by linarith)
                      linarith
                    have hr2 : P (E 0) - P (E 21) ≤ (5 / 96) := by
                      have hr := hreflect 5 0 21 (by decide)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith
                    have hb0 := hnonneg 23 24 (by decide)
                    have hbound : ((631 / 8640) : ℝ) ≤ 1 / 12 := by norm_num
                    linear_combination 1 * hr0 +
                      1 * hr1 +
                      1 * hr2 +
                      1 * hb0 +
                      hbase +
                      hbound
            · have hr0 : (P (E 9) - P (E 24)) + (P (E 23) - P (E 30) + p) ≤ (31 / 540) := by
                have hc := hpair 9 23 (by norm_num [E]; linarith)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith [hwindow 9 24 (by decide), hwindowDonor 23 (by norm_num [E]; linarith)]
              have hr1 : P (E 21) - P (E 9) ≤ (-11 / 288) := by
                have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                  (by apply min_le_of_right_le; norm_num [E]; linarith)
                have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                  exact max_le (by norm_num) (by linarith)
                linarith
              have hr2 : P (E 0) - P (E 22) ≤ (41 / 720) := by
                have hr := hreflect 5 0 22 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hb0 := hnonneg 21 22 (by decide)
              have hb1 := hnonneg 23 24 (by decide)
              have hbound : ((329 / 4320) : ℝ) ≤ 1 / 12 := by norm_num
              linear_combination 1 * hr0 +
                1 * hr1 +
                1 * hr2 +
                1 * hb0 +
                1 * hb1 +
                hbase +
                hbound
    · rcases le_or_gt w (7 / 180) with hsplit | hsplit
      · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
      · rcases le_or_gt a (61 / 540) with hsplit | hsplit
        · rcases le_or_gt p (2 / 135) with hsplit | hsplit
          · rcases le_or_gt w (2 / 45) with hsplit | hsplit
            · rcases le_or_gt a (121 / 1080) with hsplit | hsplit
              · have hr0 : (P (E 9) - P (E 24)) + (P (E 22) - P (E 30) + p) ≤ (121 / 2160) := by
                  have hc := hpair 9 22 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 9 24 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
                have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (121 / 2160) := by
                  have hc := hpair 15 15 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 12) - P (E 26)) ≤ (121 / 1080) := by
                  have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (3 / 4) * a)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                  linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                    hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                    hwindowAt 12 26 ((23 / 60 : ℝ) - (3 / 4) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                have hr3 : (P (E 7) - P (E 22)) + (P (E 7) - P (E 22)) + (P (E 0) - P (E 12)) ≤ (121 / 1080) := by
                  have hc := htriple ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (-11 / 60) * a)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                  linarith [hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                    hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                    hwindowAt 0 12 ((23 / 60 : ℝ) - (-11 / 60) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                have hr4 : P (E 22) - P (E 9) ≤ (-23 / 576) := by
                  have hg := hgrowth 9 22 (by norm_num [E]; linarith)
                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                    exact max_le (by norm_num) (by linarith)
                  linarith
                have hb0 := hnonneg 0 7 (by decide)
                have hb1 := hnonneg 7 9 (by decide)
                have hb2 := hnonneg 9 22 (by decide)
                have hb3 := hnonneg 22 24 (by decide)
                have hb4 := hnonneg 24 26 (by decide)
                have hb5 := hnonneg 26 28 (by decide)
                have hb6 := hnonneg 28 30 (by decide)
                have hpcap : p ≤ (2 / 135) := by linarith
                have hbound : ((26234567957 / 320000000000) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination (166666667 / 500000000) * hr0 +
                  (166666667 / 500000000) * hr1 +
                  (166666667 / 500000000) * hr2 +
                  (166666667 / 500000000) * hr3 +
                  (1000000001 / 1000000000) * hr4 +
                  (1 / 500000000) * hb0 +
                  (66666667 / 100000000) * hb1 +
                  (3 / 1000000000) * hb2 +
                  (66666667 / 100000000) * hb3 +
                  (41666667 / 125000000) * hb4 +
                  (1 / 500000000) * hb5 +
                  (1 / 500000000) * hb6 +
                  (333333333 / 500000000) * hpcap +
                  hbase +
                  hbound
              · rcases le_or_gt p (1 / 72) with hsplit | hsplit
                · rcases le_or_gt w (1 / 24) with hsplit | hsplit
                  · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
                  · rcases le_or_gt a (9 / 80) with hsplit | hsplit
                    · have hr0 : (P (E 9) - P (E 24)) + (P (E 23) - P (E 30) + p) ≤ (9 / 160) := by
                        have hc := hpair 9 23 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 9 24 (by decide), hwindowDonor 23 (by norm_num [E]; linarith)]
                      have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (9 / 160) := by
                        have hc := hpair 15 15 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                      have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 12) - P (E 26)) ≤ (9 / 80) := by
                        have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (221 / 300) * a)
                          (by linarith) (by linarith) (by linarith) (by linarith)
                        linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                          hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                          hwindowAt 12 26 ((23 / 60 : ℝ) - (221 / 300) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                      have hr3 : (P (E 7) - P (E 22)) + (P (E 7) - P (E 22)) + (P (E 0) - P (E 12)) ≤ (9 / 80) := by
                        have hc := htriple ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (-59 / 300) * a)
                          (by linarith) (by linarith) (by linarith) (by linarith)
                        linarith [hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                          hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                          hwindowAt 0 12 ((23 / 60 : ℝ) - (-59 / 300) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                      have hr4 : P (E 22) - P (E 9) ≤ (-5 / 128) := by
                        have hg := hgrowth 9 22 (by norm_num [E]; linarith)
                          (by apply min_le_of_right_le; norm_num [E]; linarith)
                        have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                          exact max_le (by norm_num) (by linarith)
                        linarith
                      have hb0 := hnonneg 0 7 (by decide)
                      have hb1 := hnonneg 7 9 (by decide)
                      have hb2 := hnonneg 9 22 (by decide)
                      have hb3 := hnonneg 22 23 (by decide)
                      have hb4 := hnonneg 23 24 (by decide)
                      have hb5 := hnonneg 24 26 (by decide)
                      have hb6 := hnonneg 26 28 (by decide)
                      have hb7 := hnonneg 28 30 (by decide)
                      have hpcap : p ≤ (1 / 72) := by linarith
                      have hbound : ((3307870379 / 40000000000) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination (166666667 / 500000000) * hr0 +
                        (166666667 / 500000000) * hr1 +
                        (166666667 / 500000000) * hr2 +
                        (166666667 / 500000000) * hr3 +
                        1 * hr4 +
                        (1 / 500000000) * hb0 +
                        (66666667 / 100000000) * hb1 +
                        (1 / 250000000) * hb2 +
                        (41666667 / 125000000) * hb3 +
                        (66666667 / 100000000) * hb4 +
                        (41666667 / 125000000) * hb5 +
                        (1 / 500000000) * hb6 +
                        (1 / 500000000) * hb7 +
                        (333333333 / 500000000) * hpcap +
                        hbase +
                        hbound
                    · rcases le_or_gt p (29 / 2160) with hsplit | hsplit
                      · have hr0 : (P (E 7) - P (E 22)) + (P (E 23) - P (E 30) + p) ≤ (61 / 1080) := by
                          have hc := hpair 7 23 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 7 22 (by decide), hwindowDonor 23 (by norm_num [E]; linarith)]
                        have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (61 / 1080) := by
                          have hc := hpair 15 15 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                        have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 11) - P (E 25)) ≤ (61 / 540) := by
                          have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (73 / 100) * a)
                            (by linarith) (by linarith) (by linarith) (by linarith)
                          linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                            hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                            hwindowAt 11 25 ((23 / 60 : ℝ) - (73 / 100) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                        have hr3 : (P (E 7) - P (E 22)) + (P (E 7) - P (E 22)) + (P (E 0) - P (E 11)) ≤ (61 / 540) := by
                          have hc := htriple ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (-61 / 300) * a)
                            (by linarith) (by linarith) (by linarith) (by linarith)
                          linarith [hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                            hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                            hwindowAt 0 11 ((23 / 60 : ℝ) - (-61 / 300) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                        have hr4 : P (E 22) - P (E 9) ≤ (-7 / 180) := by
                          have hg := hgrowth 9 22 (by norm_num [E]; linarith)
                            (by apply min_le_of_right_le; norm_num [E]; linarith)
                          have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                            exact max_le (by norm_num) (by linarith)
                          linarith
                        have hb0 := hnonneg 0 7 (by decide)
                        have hb1 := hnonneg 7 9 (by decide)
                        have hb2 := hnonneg 9 22 (by decide)
                        have hb3 := hnonneg 22 23 (by decide)
                        have hb4 := hnonneg 23 25 (by decide)
                        have hb5 := hnonneg 25 28 (by decide)
                        have hb6 := hnonneg 28 30 (by decide)
                        have hpcap : p ≤ (29 / 2160) := by linarith
                        have hbound : ((3320987663 / 40000000000) : ℝ) ≤ 1 / 12 := by norm_num
                        linear_combination (166666667 / 500000000) * hr0 +
                          (166666667 / 500000000) * hr1 +
                          (166666667 / 500000000) * hr2 +
                          (166666667 / 500000000) * hr3 +
                          1 * hr4 +
                          (1 / 500000000) * hb0 +
                          (250000001 / 250000000) * hb1 +
                          (1 / 250000000) * hb2 +
                          (1 / 500000000) * hb3 +
                          (41666667 / 125000000) * hb4 +
                          (1 / 500000000) * hb5 +
                          (1 / 500000000) * hb6 +
                          (333333333 / 500000000) * hpcap +
                          hbase +
                          hbound
                      · have hr0 : (P (E 7) - P (E 22)) + (P (E 22) - P (E 30) + p) ≤ (61 / 1080) := by
                          have hc := hpair 7 22 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 7 22 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
                        have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (61 / 1080) := by
                          have hc := hpair 15 15 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                        have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 11) - P (E 25)) ≤ (61 / 540) := by
                          have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (73 / 100) * a)
                            (by linarith) (by linarith) (by linarith) (by linarith)
                          linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                            hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                            hwindowAt 11 25 ((23 / 60 : ℝ) - (73 / 100) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                        have hr3 : (P (E 7) - P (E 22)) + (P (E 7) - P (E 22)) + (P (E 0) - P (E 11)) ≤ (61 / 540) := by
                          have hc := htriple ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (-61 / 300) * a)
                            (by linarith) (by linarith) (by linarith) (by linarith)
                          linarith [hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                            hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                            hwindowAt 0 11 ((23 / 60 : ℝ) - (-61 / 300) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                        have hr4 : P (E 22) - P (E 9) ≤ (-29 / 720) := by
                          have hg := hgrowth 9 22 (by norm_num [E]; linarith)
                            (by apply min_le_of_right_le; norm_num [E]; linarith)
                          have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                            exact max_le (by norm_num) (by linarith)
                          linarith
                        have hb0 := hnonneg 0 7 (by decide)
                        have hb1 := hnonneg 7 9 (by decide)
                        have hb2 := hnonneg 9 22 (by decide)
                        have hb3 := hnonneg 22 23 (by decide)
                        have hb4 := hnonneg 23 25 (by decide)
                        have hb5 := hnonneg 25 29 (by decide)
                        have hb6 := hnonneg 29 30 (by decide)
                        have hpcap : p ≤ (1 / 72) := by linarith
                        have hbound : ((14750000039 / 180000000000) : ℝ) ≤ 1 / 12 := by norm_num
                        linear_combination (166666667 / 500000000) * hr0 +
                          (166666667 / 500000000) * hr1 +
                          (166666667 / 500000000) * hr2 +
                          (166666667 / 500000000) * hr3 +
                          1 * hr4 +
                          (1 / 500000000) * hb0 +
                          (250000001 / 250000000) * hb1 +
                          (1 / 250000000) * hb2 +
                          (41666667 / 125000000) * hb3 +
                          (41666667 / 125000000) * hb4 +
                          (1 / 500000000) * hb5 +
                          (1 / 500000000) * hb6 +
                          (333333333 / 500000000) * hpcap +
                          hbase +
                          hbound
                · have hr0 : (P (E 9) - P (E 24)) + (P (E 20) - P (E 30)) ≤ (61 / 1080) := by
                    have hc := hpair 9 20 (by norm_num [E]; linarith)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith [hwindow 9 24 (by decide), hwindow 20 30 (by decide)]
                  have hr1 : P (E 22) - P (E 9) ≤ (-1 / 24) := by
                    have hg := hgrowth 9 22 (by norm_num [E]; linarith)
                      (by apply min_le_of_right_le; norm_num [E]; linarith)
                    have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                      exact max_le (by norm_num) (by linarith)
                    linarith
                  have hr2 : P (E 0) - P (E 20) ≤ (1 / 20) := by
                    have hr := hreflect 5 0 20 (by decide)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith
                  have hb0 := hnonneg 22 24 (by decide)
                  have hpcap : p ≤ (2 / 135) := by linarith
                  have hbound : ((43 / 540) : ℝ) ≤ 1 / 12 := by norm_num
                  linear_combination 1 * hr0 +
                    1 * hr1 +
                    1 * hr2 +
                    1 * hb0 +
                    1 * hpcap +
                    hbase +
                    hbound
            · rcases le_or_gt a (121 / 1080) with hsplit | hsplit
              · have hr0 : (P (E 7) - P (E 22)) + (P (E 25) - P (E 30) + p) ≤ (121 / 2160) := by
                  have hc := hpair 7 25 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 7 22 (by decide), hwindowDonor 25 (by norm_num [E]; linarith)]
                have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (121 / 2160) := by
                  have hc := hpair 15 15 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 12) - P (E 27)) ≤ (121 / 1080) := by
                  have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (4 / 5) * a)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                  linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                    hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                    hwindowAt 12 27 ((23 / 60 : ℝ) - (4 / 5) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                have hr3 : (P (E 7) - P (E 22)) + (P (E 7) - P (E 22)) + (P (E 0) - P (E 13)) ≤ (121 / 1080) := by
                  have hc := htriple ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (-2 / 15) * a)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                  linarith [hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                    hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                    hwindowAt 0 13 ((23 / 60 : ℝ) - (-2 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                have hr4 : P (E 22) - P (E 8) ≤ (-23 / 576) := by
                  have hg := hgrowth 8 22 (by norm_num [E]; linarith)
                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                    exact max_le (by norm_num) (by linarith)
                  linarith
                have hb0 := hnonneg 0 7 (by decide)
                have hb1 := hnonneg 7 8 (by decide)
                have hb2 := hnonneg 8 12 (by decide)
                have hb3 := hnonneg 12 13 (by decide)
                have hb4 := hnonneg 13 22 (by decide)
                have hb5 := hnonneg 22 25 (by decide)
                have hb6 := hnonneg 25 27 (by decide)
                have hb7 := hnonneg 27 28 (by decide)
                have hb8 := hnonneg 28 30 (by decide)
                have hpcap : p ≤ (2 / 135) := by linarith
                have hbound : ((14756944483 / 180000000000) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination (166666667 / 500000000) * hr0 +
                  (166666667 / 500000000) * hr1 +
                  (166666667 / 500000000) * hr2 +
                  (166666667 / 500000000) * hr3 +
                  1 * hr4 +
                  (1 / 500000000) * hb0 +
                  (250000001 / 250000000) * hb1 +
                  (1 / 250000000) * hb2 +
                  (166666669 / 500000000) * hb3 +
                  (1 / 250000000) * hb4 +
                  (1 / 500000000) * hb5 +
                  (41666667 / 125000000) * hb6 +
                  (1 / 500000000) * hb7 +
                  (1 / 500000000) * hb8 +
                  (333333333 / 500000000) * hpcap +
                  hbase +
                  hbound
              · have hr0 : (P (E 8) - P (E 23)) + (P (E 22) - P (E 30) + p) ≤ (61 / 1080) := by
                  have hc := hpair 8 22 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 8 23 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
                have hr1 : P (E 22) - P (E 8) ≤ (-7 / 180) := by
                  have hg := hgrowth 8 22 (by norm_num [E]; linarith)
                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                    exact max_le (by norm_num) (by linarith)
                  linarith
                have hr2 : P (E 0) - P (E 22) ≤ (89 / 1440) := by
                  have hr := hreflect 5 0 22 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hb0 := hnonneg 22 23 (by decide)
                have hbound : ((343 / 4320) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination 1 * hr0 +
                  1 * hr1 +
                  1 * hr2 +
                  1 * hb0 +
                  hbase +
                  hbound
          · have hr0 : (P (E 8) - P (E 23)) + (P (E 22) - P (E 30) + p) ≤ (61 / 1080) := by
              have hc := hpair 8 22 (by norm_num [E]; linarith)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindow 8 23 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
            have hr1 : (P (E 13) - P (E 28)) + (P (E 16) - P (E 30)) ≤ (61 / 1080) := by
              have hc := hpair 13 16 (by norm_num [E]; linarith)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindow 13 28 (by decide), hwindow 16 30 (by decide)]
            have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 12) - P (E 27)) ≤ (61 / 540) := by
              have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (4 / 5) * a)
                (by linarith) (by linarith) (by linarith) (by linarith)
              linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                hwindowAt 12 27 ((23 / 60 : ℝ) - (4 / 5) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
            have hr3 : (P (E 7) - P (E 22)) + (P (E 7) - P (E 22)) + (P (E 0) - P (E 13)) ≤ (61 / 540) := by
              have hc := htriple ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (7 / 15) * a) ((23 / 60 : ℝ) - (-2 / 15) * a)
                (by linarith) (by linarith) (by linarith) (by linarith)
              linarith [hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                hwindowAt 7 22 ((23 / 60 : ℝ) - (7 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                hwindowAt 0 13 ((23 / 60 : ℝ) - (-2 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
            have hr4 : P (E 22) - P (E 8) ≤ (-2 / 45) := by
              have hg := hgrowth 8 22 (by norm_num [E]; linarith)
                (by apply min_le_of_right_le; norm_num [E]; linarith)
              have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                exact max_le (by norm_num) (by linarith)
              linarith
            have hb0 := hnonneg 7 8 (by decide)
            have hb1 := hnonneg 12 13 (by decide)
            have hb2 : P (E 15) - P (E 16) ≤ (61 / 8100) := by
              have hb := hwidth 15 16 (by decide)
              norm_num at hb
              linarith
            have hb3 := hnonneg 22 23 (by decide)
            have hb4 := hnonneg 23 24 (by decide)
            have hb5 := hnonneg 24 27 (by decide)
            have hb6 := hnonneg 27 28 (by decide)
            have hb7 := hnonneg 28 30 (by decide)
            have hbound : ((6049 / 81000) : ℝ) ≤ 1 / 12 := by norm_num
            linear_combination 1 * hr0 +
              (2 / 5) * hr1 +
              (1 / 5) * hr2 +
              (3 / 5) * hr3 +
              (11 / 5) * hr4 +
              (6 / 5) * hb0 +
              (1 / 5) * hb1 +
              (2 / 5) * hb2 +
              2 * hb3 +
              1 * hb4 +
              1 * hb5 +
              (4 / 5) * hb6 +
              (2 / 5) * hb7 +
              hbase +
              hbound
        · rcases le_or_gt p (2 / 135) with hsplit | hsplit
          · rcases le_or_gt w (2 / 45) with hsplit | hsplit
            · rcases le_or_gt a (41 / 360) with hsplit | hsplit
              · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (41 / 720) := by
                  have hc := hpair 0 28 (by norm_num [E])
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                have hr1 : (P (E 13) - P (E 28)) + (P (E 15) - P (E 30)) ≤ (41 / 720) := by
                  have hc := hpair 13 15 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 13 28 (by decide), hwindow 15 30 (by decide)]
                have hr2 : (P (E 6) - P (E 21)) + (P (E 6) - P (E 21)) + (P (E 0) - P (E 13)) ≤ (41 / 360) := by
                  have hc := htriple ((23 / 60 : ℝ) - (2 / 5) * a) ((23 / 60 : ℝ) - (2 / 5) * a) ((23 / 60 : ℝ) - (-47 / 600) * a)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                  linarith [hwindowAt 6 21 ((23 / 60 : ℝ) - (2 / 5) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                    hwindowAt 6 21 ((23 / 60 : ℝ) - (2 / 5) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                    hwindowAt 0 13 ((23 / 60 : ℝ) - (-47 / 600) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                have hr3 : P (E 21) - P (E 9) ≤ (-7 / 180) := by
                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                    exact max_le (by norm_num) (by linarith)
                  linarith
                have hb0 := hnonneg 6 9 (by decide)
                have hpcap : p ≤ (2 / 135) := by linarith
                have hbound : ((89 / 1080) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination (1 / 2) * hr0 +
                  (1 / 2) * hr1 +
                  (1 / 2) * hr2 +
                  1 * hr3 +
                  1 * hb0 +
                  (1 / 2) * hpcap +
                  hbase +
                  hbound
              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (31 / 540) := by
                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                have hr1 : P (E 21) - P (E 9) ≤ (-7 / 180) := by
                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                    exact max_le (by norm_num) (by linarith)
                  linarith
                have hr2 : P (E 0) - P (E 19) ≤ (17 / 360) := by
                  have hr := hreflect 5 0 19 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hb0 := hnonneg 21 22 (by decide)
                have hb1 := hnonneg 22 24 (by decide)
                have hpcap : p ≤ (1 / 72) := by linarith
                have hbound : ((43 / 540) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination 1 * hr0 +
                  1 * hr1 +
                  1 * hr2 +
                  1 * hb0 +
                  1 * hb1 +
                  1 * hpcap +
                  hbase +
                  hbound
            · have hr0 : (P (E 6) - P (E 21)) + (P (E 22) - P (E 30) + p) ≤ (31 / 540) := by
                have hc := hpair 6 22 (by norm_num [E]; linarith)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith [hwindow 6 21 (by decide), hwindowDonor 22 (by norm_num [E]; linarith)]
              have hr1 : P (E 21) - P (E 9) ≤ (-7 / 180) := by
                have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                  (by apply min_le_of_right_le; norm_num [E]; linarith)
                have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                  exact max_le (by norm_num) (by linarith)
                linarith
              have hr2 : P (E 0) - P (E 22) ≤ (1 / 18) := by
                have hr := hreflect 5 0 22 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hb0 := hnonneg 6 9 (by decide)
              have hbound : ((2 / 27) : ℝ) ≤ 1 / 12 := by norm_num
              linear_combination 1 * hr0 +
                1 * hr1 +
                1 * hr2 +
                1 * hb0 +
                hbase +
                hbound
          · exact (hfillTarget 7 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
  · rcases le_or_gt p (7 / 540) with hsplit | hsplit
    · rcases le_or_gt w (7 / 180) with hsplit | hsplit
      · rcases le_or_gt a (7 / 60) with hsplit | hsplit
        · rcases le_or_gt p (1 / 90) with hsplit | hsplit
          · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (7 / 120) := by
              have hc := hpair 15 15 (by norm_num [E]; linarith)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
            have hr1 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 10) - P (E 24)) ≤ (7 / 60) := by
              have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (37 / 60) * a)
                (by linarith) (by linarith) (by linarith) (by linarith)
              linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                hwindowAt 10 24 ((23 / 60 : ℝ) - (37 / 60) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
            have hr2 : P (E 20) - P (E 10) ≤ (-1 / 32) := by
              have hg := hgrowth 10 20 (by norm_num [E]; linarith)
                (by apply min_le_of_right_le; norm_num [E]; linarith)
              have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                exact max_le (by norm_num) (by linarith)
              linarith
            have hb0 := hnonneg 20 22 (by decide)
            have hb1 := hnonneg 22 24 (by decide)
            have hpcap : p ≤ (1 / 90) := by linarith
            have hbound : ((239 / 2880) : ℝ) ≤ 1 / 12 := by norm_num
            linear_combination (1 / 2) * hr0 +
              (1 / 2) * hr1 +
              (1 / 2) * hr2 +
              (1 / 2) * hb0 +
              (1 / 2) * hb1 +
              1 * hpcap +
              hbase +
              hbound
          · rcases le_or_gt w (1 / 30) with hsplit | hsplit
            · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (7 / 120) := by
                have hc := hpair 15 15 (by norm_num [E]; linarith)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
              have hr1 : P (E 0) - P (E 16) ≤ (1 / 30) := by
                have hr := hreflect 5 0 16 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hb0 := hnonneg 15 16 (by decide)
              have hpcap : p ≤ (1 / 90) := by linarith
              have hbound : ((53 / 720) : ℝ) ≤ 1 / 12 := by norm_num
              linear_combination (1 / 2) * hr0 +
                1 * hr1 +
                1 * hb0 +
                1 * hpcap +
                hbase +
                hbound
            · rcases le_or_gt a (25 / 216) with hsplit | hsplit
              · rcases le_or_gt p (13 / 1080) with hsplit | hsplit
                · rcases le_or_gt w (13 / 360) with hsplit | hsplit
                  · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (25 / 432) := by
                      have hc := hpair 15 15 (by norm_num [E]; linarith)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                    have hr1 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 10) - P (E 24)) ≤ (25 / 216) := by
                      have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (373 / 600) * a)
                        (by linarith) (by linarith) (by linarith) (by linarith)
                      linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                        hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                        hwindowAt 10 24 ((23 / 60 : ℝ) - (373 / 600) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                    have hr2 : P (E 21) - P (E 10) ≤ (-1 / 30) := by
                      have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                        (by apply min_le_of_right_le; norm_num [E]; linarith)
                      have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                        exact max_le (by norm_num) (by linarith)
                      linarith
                    have hb0 := hnonneg 21 24 (by decide)
                    have hpcap : p ≤ (13 / 1080) := by linarith
                    have hbound : ((71 / 864) : ℝ) ≤ 1 / 12 := by norm_num
                    linear_combination (1 / 2) * hr0 +
                      (1 / 2) * hr1 +
                      (1 / 2) * hr2 +
                      (1 / 2) * hb0 +
                      1 * hpcap +
                      hbase +
                      hbound
                  · rcases le_or_gt a (83 / 720) with hsplit | hsplit
                    · rcases le_or_gt p (5 / 432) with hsplit | hsplit
                      · rcases le_or_gt w (3 / 80) with hsplit | hsplit
                        · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (83 / 1440) := by
                            have hc := hpair 10 18 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                          have hr1 : P (E 21) - P (E 10) ≤ (-13 / 384) := by
                            have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr2 : P (E 0) - P (E 18) ≤ (43 / 960) := by
                            have hr := hreflect 5 0 18 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 21 22 (by decide)
                          have hb1 := hnonneg 22 25 (by decide)
                          have hpcap : p ≤ (5 / 432) := by linarith
                          have hbound : ((277 / 3456) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination 1 * hr0 +
                            1 * hr1 +
                            1 * hr2 +
                            1 * hb0 +
                            1 * hb1 +
                            1 * hpcap +
                            hbase +
                            hbound
                        · rcases le_or_gt a (497 / 4320) with hsplit | hsplit
                          · rcases le_or_gt p (49 / 4320) with hsplit | hsplit
                            · linarith
                            · rcases le_or_gt w (11 / 288) with hsplit | hsplit
                              · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (497 / 8640) := by
                                  have hc := hpair 15 15 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                                have hr1 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 10) - P (E 24)) ≤ (497 / 4320) := by
                                  have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (16 / 25) * a)
                                    (by linarith) (by linarith) (by linarith) (by linarith)
                                  linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                                    hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                                    hwindowAt 10 24 ((23 / 60 : ℝ) - (16 / 25) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                                have hr2 : P (E 21) - P (E 10) ≤ (-79 / 2304) := by
                                  have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (5 / 432) := by linarith
                                have hbound : ((5579 / 69120) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination (1 / 2) * hr0 +
                                  (1 / 2) * hr1 +
                                  (1 / 2) * hr2 +
                                  (1 / 2) * hb0 +
                                  (1 / 2) * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (497 / 8640) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-79 / 2304) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (17 / 360) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (5 / 432) := by linarith
                                have hbound : ((21 / 256) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                          · have hr0 : P (E 20) - P (E 10) ≤ (-13 / 384) := by
                              have hg := hgrowth 10 20 (by norm_num [E]; linarith)
                                (by apply min_le_of_right_le; norm_num [E]; linarith)
                              have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                exact max_le (by norm_num) (by linarith)
                              linarith
                            have hr1 : P (E 0) - P (E 19) ≤ (53 / 1152) := by
                              have hr := hreflect 5 0 19 (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith
                            have hr2 : P (E 10) - P (E 30) ≤ (53 / 1152) := by
                              have hr := hreflect 6 10 30 (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith
                            have hb0 : P (E 19) - P (E 20) ≤ (83 / 10800) := by
                              have hb := hwidth 19 20 (by decide)
                              norm_num at hb
                              linarith
                            have hpcap : p ≤ (5 / 432) := by linarith
                            have hbound : ((6689 / 86400) : ℝ) ≤ 1 / 12 := by norm_num
                            linear_combination 1 * hr0 +
                              1 * hr1 +
                              1 * hr2 +
                              1 * hb0 +
                              1 * hpcap +
                              hbase +
                              hbound
                      · rcases le_or_gt w (3 / 80) with hsplit | hsplit
                        · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (83 / 1440) := by
                            have hc := hpair 10 18 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                          have hr1 : P (E 21) - P (E 10) ≤ (-5 / 144) := by
                            have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr2 : P (E 0) - P (E 18) ≤ (31 / 720) := by
                            have hr := hreflect 5 0 18 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 21 25 (by decide)
                          have hpcap : p ≤ (13 / 1080) := by linarith
                          have hbound : ((337 / 4320) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination 1 * hr0 +
                            1 * hr1 +
                            1 * hr2 +
                            1 * hb0 +
                            1 * hpcap +
                            hbase +
                            hbound
                        · rcases le_or_gt a (497 / 4320) with hsplit | hsplit
                          · rcases le_or_gt p (17 / 1440) with hsplit | hsplit
                            · rcases le_or_gt w (11 / 288) with hsplit | hsplit
                              · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (497 / 8640) := by
                                  have hc := hpair 10 18 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                                have hr1 : P (E 21) - P (E 10) ≤ (-5 / 144) := by
                                  have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 18) ≤ (13 / 288) := by
                                  have hr := hreflect 5 0 18 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 25 (by decide)
                                have hpcap : p ≤ (17 / 1440) := by linarith
                                have hbound : ((689 / 8640) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (497 / 8640) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-5 / 144) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (17 / 360) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (17 / 1440) := by linarith
                                have hbound : ((707 / 8640) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                            · rcases le_or_gt w (11 / 288) with hsplit | hsplit
                              · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (497 / 8640) := by
                                  have hc := hpair 10 18 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                                have hr1 : P (E 21) - P (E 10) ≤ (-17 / 480) := by
                                  have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 18) ≤ (7 / 160) := by
                                  have hr := hreflect 5 0 18 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 25 (by decide)
                                have hpcap : p ≤ (13 / 1080) := by linarith
                                have hbound : ((673 / 8640) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (497 / 8640) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-17 / 480) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (11 / 240) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (13 / 1080) := by linarith
                                have hbound : ((691 / 8640) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                          · have hr0 : P (E 20) - P (E 10) ≤ (-5 / 144) := by
                              have hg := hgrowth 10 20 (by norm_num [E]; linarith)
                                (by apply min_le_of_right_le; norm_num [E]; linarith)
                              have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                exact max_le (by norm_num) (by linarith)
                              linarith
                            have hr1 : P (E 0) - P (E 19) ≤ (13 / 288) := by
                              have hr := hreflect 5 0 19 (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith
                            have hr2 : P (E 10) - P (E 30) ≤ (13 / 288) := by
                              have hr := hreflect 6 10 30 (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith
                            have hb0 : P (E 19) - P (E 20) ≤ (83 / 10800) := by
                              have hb := hwidth 19 20 (by decide)
                              norm_num at hb
                              linarith
                            have hpcap : p ≤ (13 / 1080) := by linarith
                            have hbound : ((271 / 3600) : ℝ) ≤ 1 / 12 := by norm_num
                            linear_combination 1 * hr0 +
                              1 * hr1 +
                              1 * hr2 +
                              1 * hb0 +
                              1 * hpcap +
                              hbase +
                              hbound
                    · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (25 / 432) := by
                        have hc := hpair 10 18 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                      have hr1 : P (E 20) - P (E 10) ≤ (-1 / 30) := by
                        have hg := hgrowth 10 20 (by norm_num [E]; linarith)
                          (by apply min_le_of_right_le; norm_num [E]; linarith)
                        have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                          exact max_le (by norm_num) (by linarith)
                        linarith
                      have hr2 : P (E 0) - P (E 18) ≤ (43 / 960) := by
                        have hr := hreflect 5 0 18 (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith
                      have hb0 := hnonneg 20 22 (by decide)
                      have hb1 := hnonneg 22 25 (by decide)
                      have hpcap : p ≤ (13 / 1080) := by linarith
                      have hbound : ((703 / 8640) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination 1 * hr0 +
                        1 * hr1 +
                        1 * hr2 +
                        1 * hb0 +
                        1 * hb1 +
                        1 * hpcap +
                        hbase +
                        hbound
                · rcases le_or_gt w (13 / 360) with hsplit | hsplit
                  · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
                  · rcases le_or_gt a (83 / 720) with hsplit | hsplit
                    · rcases le_or_gt p (1 / 80) with hsplit | hsplit
                      · rcases le_or_gt w (3 / 80) with hsplit | hsplit
                        · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (83 / 1440) := by
                            have hc := hpair 10 18 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                          have hr1 : P (E 21) - P (E 10) ≤ (-13 / 360) := by
                            have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                              (by apply min_le_of_right_le; norm_num [E]; linarith)
                            have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                              exact max_le (by norm_num) (by linarith)
                            linarith
                          have hr2 : P (E 0) - P (E 18) ≤ (29 / 720) := by
                            have hr := hreflect 5 0 18 (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith
                          have hb0 := hnonneg 21 25 (by decide)
                          have hpcap : p ≤ (1 / 80) := by linarith
                          have hbound : ((107 / 1440) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination 1 * hr0 +
                            1 * hr1 +
                            1 * hr2 +
                            1 * hb0 +
                            1 * hpcap +
                            hbase +
                            hbound
                        · rcases le_or_gt a (497 / 4320) with hsplit | hsplit
                          · rcases le_or_gt p (53 / 4320) with hsplit | hsplit
                            · rcases le_or_gt w (11 / 288) with hsplit | hsplit
                              · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (497 / 8640) := by
                                  have hc := hpair 10 18 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                                have hr1 : P (E 21) - P (E 10) ≤ (-13 / 360) := by
                                  have hg := hgrowth 10 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 18) ≤ (61 / 1440) := by
                                  have hr := hreflect 5 0 18 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 25 (by decide)
                                have hpcap : p ≤ (53 / 4320) := by linarith
                                have hbound : ((73 / 960) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                              · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (497 / 8640) := by
                                  have hc := hpair 9 19 (by norm_num [E]; linarith)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                                have hr1 : P (E 21) - P (E 9) ≤ (-13 / 360) := by
                                  have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                                    (by apply min_le_of_right_le; norm_num [E]; linarith)
                                  have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                    exact max_le (by norm_num) (by linarith)
                                  linarith
                                have hr2 : P (E 0) - P (E 19) ≤ (2 / 45) := by
                                  have hr := hreflect 5 0 19 (by decide)
                                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                  linarith
                                have hb0 := hnonneg 21 22 (by decide)
                                have hb1 := hnonneg 22 24 (by decide)
                                have hpcap : p ≤ (53 / 4320) := by linarith
                                have hbound : ((5 / 64) : ℝ) ≤ 1 / 12 := by norm_num
                                linear_combination 1 * hr0 +
                                  1 * hr1 +
                                  1 * hr2 +
                                  1 * hb0 +
                                  1 * hb1 +
                                  1 * hpcap +
                                  hbase +
                                  hbound
                            · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (497 / 8640) := by
                                have hc := hpair 0 28 (by norm_num [E])
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                              have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (497 / 8640) := by
                                have hc := hpair 15 15 (by norm_num [E]; linarith)
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                              have hr2 : P (E 0) - P (E 18) ≤ (31 / 720) := by
                                have hr := hreflect 5 0 18 (by decide)
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith
                              have hb0 : P (E 18) - P (E 21) ≤ (497 / 21600) := by
                                have hb := hwidth 18 21 (by decide)
                                norm_num at hb
                                linarith
                              have hb1 := hforbid 1 6 21 28 (by decide) (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              have hpcap : p ≤ (1 / 80) := by linarith
                              have hbound : ((14243 / 172800) : ℝ) ≤ 1 / 12 := by norm_num
                              linear_combination (1 / 2) * hr0 +
                                (1 / 4) * hr1 +
                                (1 / 2) * hr2 +
                                (1 / 2) * hb0 +
                                (1 / 2) * hb1 +
                                (1 / 2) * hpcap +
                                hbase +
                                hbound
                          · have hr0 : P (E 20) - P (E 10) ≤ (-13 / 360) := by
                              have hg := hgrowth 10 20 (by norm_num [E]; linarith)
                                (by apply min_le_of_right_le; norm_num [E]; linarith)
                              have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                                exact max_le (by norm_num) (by linarith)
                              linarith
                            have hr1 : P (E 0) - P (E 19) ≤ (61 / 1440) := by
                              have hr := hreflect 5 0 19 (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith
                            have hr2 : P (E 10) - P (E 30) ≤ (61 / 1440) := by
                              have hr := hreflect 6 10 30 (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith
                            have hb0 : P (E 19) - P (E 20) ≤ (83 / 10800) := by
                              have hb := hwidth 19 20 (by decide)
                              norm_num at hb
                              linarith
                            have hpcap : p ≤ (1 / 80) := by linarith
                            have hbound : ((743 / 10800) : ℝ) ≤ 1 / 12 := by norm_num
                            linear_combination 1 * hr0 +
                              1 * hr1 +
                              1 * hr2 +
                              1 * hb0 +
                              1 * hpcap +
                              hbase +
                              hbound
                      · have hr0 : (P (E 0) - P (E 15)) + (P (E 28) - P (E 30) + p) ≤ (83 / 1440) := by
                          have hc := hpair 0 28 (by norm_num [E])
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 0 15 (by decide), hwindowDonor 28 (by norm_num [E]; linarith)]
                        have hr1 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (83 / 1440) := by
                          have hc := hpair 15 15 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                        have hr2 : P (E 0) - P (E 18) ≤ (1 / 24) := by
                          have hr := hreflect 5 0 18 (by decide)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith
                        have hb0 : P (E 18) - P (E 21) ≤ (83 / 3600) := by
                          have hb := hwidth 18 21 (by decide)
                          norm_num at hb
                          linarith
                        have hb1 := hforbid 1 6 21 28 (by decide) (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        have hpcap : p ≤ (7 / 540) := by linarith
                        have hbound : ((7091 / 86400) : ℝ) ≤ 1 / 12 := by norm_num
                        linear_combination (1 / 2) * hr0 +
                          (1 / 4) * hr1 +
                          (1 / 2) * hr2 +
                          (1 / 2) * hb0 +
                          (1 / 2) * hb1 +
                          (1 / 2) * hpcap +
                          hbase +
                          hbound
                    · have hr0 : (P (E 10) - P (E 25)) + (P (E 18) - P (E 30)) ≤ (25 / 432) := by
                        have hc := hpair 10 18 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 10 25 (by decide), hwindow 18 30 (by decide)]
                      have hr1 : P (E 20) - P (E 10) ≤ (-13 / 360) := by
                        have hg := hgrowth 10 20 (by norm_num [E]; linarith)
                          (by apply min_le_of_right_le; norm_num [E]; linarith)
                        have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                          exact max_le (by norm_num) (by linarith)
                        linarith
                      have hr2 : P (E 0) - P (E 18) ≤ (29 / 720) := by
                        have hr := hreflect 5 0 18 (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith
                      have hb0 := hnonneg 20 21 (by decide)
                      have hb1 := hnonneg 21 25 (by decide)
                      have hpcap : p ≤ (1 / 80) := by linarith
                      have hbound : ((161 / 2160) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination 1 * hr0 +
                        1 * hr1 +
                        1 * hr2 +
                        1 * hb0 +
                        1 * hb1 +
                        1 * hpcap +
                        hbase +
                        hbound
              · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (7 / 120) := by
                  have hc := hpair 15 15 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                have hr1 : P (E 0) - P (E 16) ≤ (1 / 24) := by
                  have hr := hreflect 5 0 16 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hb0 := hnonneg 15 16 (by decide)
                have hpcap : p ≤ (13 / 1080) := by linarith
                have hbound : ((179 / 2160) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination (1 / 2) * hr0 +
                  1 * hr1 +
                  1 * hb0 +
                  1 * hpcap +
                  hbase +
                  hbound
        · rcases le_or_gt p (1 / 90) with hsplit | hsplit
          · rcases le_or_gt w (1 / 30) with hsplit | hsplit
            · rcases le_or_gt a (127 / 1080) with hsplit | hsplit
              · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (127 / 2160) := by
                  have hc := hpair 15 15 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                have hr1 : P (E 0) - P (E 15) ≤ (3 / 80) := by
                  have hr := hreflect 5 0 15 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hpcap : p ≤ (1 / 90) := by linarith
                have hbound : ((337 / 4320) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination (1 / 2) * hr0 +
                  1 * hr1 +
                  1 * hpcap +
                  hbase +
                  hbound
              · have hr0 : P (E 0) - P (E 14) ≤ (47 / 1440) := by
                  have hr := hreflect 5 0 14 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hr1 : P (E 12) - P (E 30) ≤ (47 / 1440) := by
                  have hr := hreflect 6 12 30 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hb0 := hnonneg 12 14 (by decide)
                have hpcap : p ≤ (11 / 1080) := by linarith
                have hbound : ((163 / 2160) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination 1 * hr0 +
                  1 * hr1 +
                  1 * hb0 +
                  1 * hpcap +
                  hbase +
                  hbound
            · have hr0 : (P (E 10) - P (E 25)) + (P (E 17) - P (E 30)) ≤ (8 / 135) := by
                have hc := hpair 10 17 (by norm_num [E]; linarith)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith [hwindow 10 25 (by decide), hwindow 17 30 (by decide)]
              have hr1 : P (E 20) - P (E 10) ≤ (-1 / 32) := by
                have hg := hgrowth 10 20 (by norm_num [E]; linarith)
                  (by apply min_le_of_right_le; norm_num [E]; linarith)
                have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                  exact max_le (by norm_num) (by linarith)
                linarith
              have hr2 : P (E 0) - P (E 17) ≤ (3 / 80) := by
                have hr := hreflect 5 0 17 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hb0 := hnonneg 20 21 (by decide)
              have hb1 := hnonneg 21 25 (by decide)
              have hpcap : p ≤ (1 / 90) := by linarith
              have hbound : ((331 / 4320) : ℝ) ≤ 1 / 12 := by norm_num
              linear_combination 1 * hr0 +
                1 * hr1 +
                1 * hr2 +
                1 * hb0 +
                1 * hb1 +
                1 * hpcap +
                hbase +
                hbound
          · have hr0 : (P (E 10) - P (E 25)) + (P (E 17) - P (E 30)) ≤ (8 / 135) := by
              have hc := hpair 10 17 (by norm_num [E]; linarith)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindow 10 25 (by decide), hwindow 17 30 (by decide)]
            have hr1 : P (E 20) - P (E 10) ≤ (-1 / 30) := by
              have hg := hgrowth 10 20 (by norm_num [E]; linarith)
                (by apply min_le_of_right_le; norm_num [E]; linarith)
              have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                exact max_le (by norm_num) (by linarith)
              linarith
            have hr2 : P (E 0) - P (E 17) ≤ (1 / 30) := by
              have hr := hreflect 5 0 17 (by decide)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith
            have hb0 := hnonneg 20 25 (by decide)
            have hpcap : p ≤ (1 / 90) := by linarith
            have hbound : ((19 / 270) : ℝ) ≤ 1 / 12 := by norm_num
            linear_combination 1 * hr0 +
              1 * hr1 +
              1 * hr2 +
              1 * hb0 +
              1 * hpcap +
              hbase +
              hbound
      · rcases le_or_gt a (7 / 60) with hsplit | hsplit
        · rcases le_or_gt p (1 / 90) with hsplit | hsplit
          · linarith
          · rcases le_or_gt w (2 / 45) with hsplit | hsplit
            · rcases le_or_gt a (25 / 216) with hsplit | hsplit
              · rcases le_or_gt p (13 / 1080) with hsplit | hsplit
                · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (25 / 432) := by
                    have hc := hpair 9 19 (by norm_num [E]; linarith)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                  have hr1 : P (E 21) - P (E 9) ≤ (-5 / 144) := by
                    have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                      (by apply min_le_of_right_le; norm_num [E]; linarith)
                    have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                      exact max_le (by norm_num) (by linarith)
                    linarith
                  have hr2 : P (E 0) - P (E 19) ≤ (17 / 360) := by
                    have hr := hreflect 5 0 19 (by decide)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith
                  have hb0 := hnonneg 21 22 (by decide)
                  have hb1 := hnonneg 22 24 (by decide)
                  have hpcap : p ≤ (13 / 1080) := by linarith
                  have hbound : ((89 / 1080) : ℝ) ≤ 1 / 12 := by norm_num
                  linear_combination 1 * hr0 +
                    1 * hr1 +
                    1 * hr2 +
                    1 * hb0 +
                    1 * hb1 +
                    1 * hpcap +
                    hbase +
                    hbound
                · have hr0 : (P (E 9) - P (E 24)) + (P (E 19) - P (E 30)) ≤ (25 / 432) := by
                    have hc := hpair 9 19 (by norm_num [E]; linarith)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith [hwindow 9 24 (by decide), hwindow 19 30 (by decide)]
                  have hr1 : P (E 21) - P (E 9) ≤ (-13 / 360) := by
                    have hg := hgrowth 9 21 (by norm_num [E]; linarith)
                      (by apply min_le_of_right_le; norm_num [E]; linarith)
                    have hshell : max 0 (2 * b - 23 / 60) ≤ 0 := by
                      exact max_le (by norm_num) (by linarith)
                    linarith
                  have hr2 : P (E 0) - P (E 19) ≤ (2 / 45) := by
                    have hr := hreflect 5 0 19 (by decide)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith
                  have hb0 := hnonneg 21 22 (by decide)
                  have hb1 := hnonneg 22 24 (by decide)
                  have hpcap : p ≤ (7 / 540) := by linarith
                  have hbound : ((19 / 240) : ℝ) ≤ 1 / 12 := by norm_num
                  linear_combination 1 * hr0 +
                    1 * hr1 +
                    1 * hr2 +
                    1 * hb0 +
                    1 * hb1 +
                    1 * hpcap +
                    hbase +
                    hbound
              · linarith
            · linarith
        · linarith
    · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim

end Erdos361.Row4
