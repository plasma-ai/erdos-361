module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Elementary
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Erdos361.UpperBound.Rows.T7.DonorPurity
import Mathlib.Tactic.FinCases
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Lev-parameter-one donor in the large triple of Row 4

The L4 leaves bound the remaining donor of difference step one and Lev parameter one. The box
proofs below use the dual weights. Adjacent terms with the same weight and the same exclusion
witness are grouped.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row4

open Shared

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- The L4 witnesses exclude the step-one donor with Lev parameter one. -/
theorem largeTriple_stepOne_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 8 / 65 ≤ a) (ha' : a ≤ 12 / 95) (hH : 1 / 12 < P (23 / 60))
    (hp : 1 / 12 - 5 / 8 * a < P (23 / 60 - 2 * a))
    (hbc : b ≤ 23 / 60 - 2 * a)
    (hw : 1 * P (23 / 60 - 2 * a) ≤ b - a) (hw' : b - a ≤ 2 * P (23 / 60 - 2 * a))
    (hb : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hspan : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hev : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ∧
      differenceStep (prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊) (leastPositive (S n)) = 1 ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ∧
      prefixMembers (S n) ⌊(23 / 60 - 2 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hfill : ∀ h : ℕ, 2 ≤ h → ∀ L R : ℝ, h * a + 2 * (b - a) - 2 * P (23 / 60 - 2 * a) < L →
      R < h * a + (h - 2) * (b - a) + 2 * P (23 / 60 - 2 * a) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, L * n ≤ z → (z : ℝ) ≤ R * n → z ∈ S n) :
    P (23 / 60) ≤ 1 / 12 := by
  set p := P (23 / 60 - 2 * a)
  set w := b - a with hwdef
  have hlim : w ≤ 23 / 60 - 3 * a := by linarith
  have hp₀ : 0 < p := by linarith
  have hpL : 1 / 228 ≤ p := by linarith
  have hpU : p ≤ 11 / 780 := by linarith
  have hwL : 1 / 228 ≤ w := by linarith
  have hwU : w ≤ 11 / 780 := by linarith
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
  have hreflect (h i j : ℕ) (hh : 1 ≤ h)
      (hlo : 1 - h * b ≤ E j) (hhi : E i ≤ 1 - h * a) : P (E i) - P (E j) ≤ 1 * w - 1 * p := by
    have h := profile_sub_le_of_stepOne_reflection_affine hP hp₀ hb hspan hev hh
      (by norm_num; linarith only [hw]) (by norm_num; linarith only [hw']) hlo hhi
    norm_num at h ⊢
    exact h
  have hforbid (k h i j : ℕ) (hk : 0 < k) (hh : 2 ≤ h)
      (hlo : 1 - (h * a + (h - 2) * w + 2 * p) ≤ k * E j)
      (hhi : k * E i ≤ 1 - (h * a + 2 * w - 2 * p)) (hu : k * E i ≤ 1) :
      P (E i) ≤ P (E j) := profile_le_of_unitBlock hP (hfill h hh) hk hlo hhi hu
  have hfillTarget (h : ℕ) (hh : 2 ≤ h) (hlo : h * a + 2 * w - 2 * p < 1)
      (hhi : 1 < h * a + (h - 2) * w + 2 * p) : False := by
    obtain ⟨n, hn, hnot⟩ := ((hfill h hh 1 1 hlo hhi).and hP.omits).exists
    exact hnot (hn n (by simp) (by simp))
  -- Box tree.
  rcases le_or_gt a (154 / 1235) with hsplit | hsplit
  · rcases le_or_gt p (137 / 14820) with hsplit | hsplit
    · rcases le_or_gt w (137 / 14820) with hsplit | hsplit
      · rcases le_or_gt a (153 / 1235) with hsplit | hsplit
        · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
        · rcases le_or_gt p (101 / 14820) with hsplit | hsplit
          · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (77 / 1235) := by
              have hc := hpair 15 15 (by norm_num [E]; linarith)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
            have hr1 : (P (E 17) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (77 / 1235) := by
              have hc := hpair 17 17 (by norm_num [E]; linarith)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindowDonor 17 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
            have hr2 : (P (E 0) - P (E 15)) + (P (E 2) - P (E 17)) + (P (E 3) - P (E 17)) ≤ (154 / 1235) := by
              have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (2 / 15) * a) ((23 / 60 : ℝ) - (23 / 150) * a)
                (by linarith) (by linarith) (by linarith) (by linarith)
              linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                hwindowAt 2 17 ((23 / 60 : ℝ) - (2 / 15) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith),
                hwindowAt 3 17 ((23 / 60 : ℝ) - (23 / 150) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
            have hr3 : P (E 1) - P (E 3) ≤ (1 / 260) := by
              have hr := hreflect 5 1 3 (by decide)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith
            have hb0 : P (E 0) - P (E 1) ≤ (154 / 18525) := by
              have hb := hwidth 0 1 (by decide)
              norm_num at hb
              linarith
            have hb1 := hnonneg 1 2 (by decide)
            have hb2 := hnonneg 2 3 (by decide)
            have hb3 := hnonneg 3 17 (by decide)
            have hb4 := hnonneg 17 19 (by decide)
            have hb5 := hnonneg 19 24 (by decide)
            have hb6 := hnonneg 24 25 (by decide)
            have hb7 := hnonneg 25 30 (by decide)
            have hpcap : p ≤ (101 / 14820) := by linarith
            have hbound : ((6159000009791 / 74100000000000) : ℝ) ≤ 1 / 12 := by norm_num
            linear_combination (166666667 / 1000000000) * hr0 +
              (166666667 / 500000000) * hr1 +
              (166666667 / 500000000) * hr2 +
              (666666667 / 1000000000) * hr3 +
              (333333333 / 500000000) * hb0 +
              (1 / 1000000000) * hb1 +
              (66666667 / 200000000) * hb2 +
              (1 / 500000000) * hb3 +
              (1 / 500000000) * hb4 +
              (1 / 500000000) * hb5 +
              (1 / 500000000) * hb6 +
              (1 / 500000000) * hb7 +
              (83333333 / 250000000) * hpcap +
              hbase +
              hbound
          · have hr0 : (P (E 4) - P (E 19)) + (P (E 21) - P (E 30) + p) ≤ (77 / 1235) := by
              have hc := hpair 4 21 (by norm_num [E]; linarith)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindow 4 19 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
            have hr1 : (P (E 6) - P (E 21)) + (P (E 19) - P (E 30) + p) ≤ (77 / 1235) := by
              have hc := hpair 6 19 (by norm_num [E]; linarith)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindow 6 21 (by decide), hwindowDonor 19 (by norm_num [E]; linarith)]
            have hr2 : P (E 1) - P (E 4) ≤ (3 / 1235) := by
              have hr := hreflect 5 1 4 (by decide)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith
            have hb0 : P (E 0) - P (E 1) ≤ (154 / 18525) := by
              have hb := hwidth 0 1 (by decide)
              norm_num at hb
              linarith
            have hb1 : P (E 4) - P (E 6) ≤ (308 / 18525) := by
              have hb := hwidth 4 6 (by decide)
              norm_num at hb
              linarith
            have hbound : ((116 / 1425) : ℝ) ≤ 1 / 12 := by norm_num
            linear_combination (1 / 2) * hr0 +
              (1 / 2) * hr1 +
              1 * hr2 +
              1 * hb0 +
              (1 / 2) * hb1 +
              hbase +
              hbound
      · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (77 / 1235) := by
          have hc := hpair 5 20 (by norm_num [E]; linarith)
            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
          linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
        have hr1 : P (E 1) - P (E 5) ≤ (11 / 1560) := by
          have hr := hreflect 5 1 5 (by decide)
            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
          linarith
        have hb0 : P (E 0) - P (E 1) ≤ (154 / 18525) := by
          have hb := hwidth 0 1 (by decide)
          norm_num at hb
          linarith
        have hbound : ((3839 / 49400) : ℝ) ≤ 1 / 12 := by norm_num
        linear_combination 1 * hr0 +
          1 * hr1 +
          1 * hb0 +
          hbase +
          hbound
    · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim
  · rcases le_or_gt p (137 / 14820) with hsplit | hsplit
    · rcases le_or_gt w (137 / 14820) with hsplit | hsplit
      · rcases le_or_gt a (31 / 247) with hsplit | hsplit
        · rcases le_or_gt p (101 / 14820) with hsplit | hsplit
          · rcases le_or_gt w (101 / 14820) with hsplit | hsplit
            · rcases le_or_gt a (309 / 2470) with hsplit | hsplit
              · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (309 / 4940) := by
                  have hc := hpair 15 15 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                have hr1 : (P (E 17) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (309 / 4940) := by
                  have hc := hpair 17 17 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindowDonor 17 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (309 / 2470) := by
                  have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (31 / 120) * a)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                  linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                    hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                    hwindowAt 4 18 ((23 / 60 : ℝ) - (31 / 120) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                have hb0 : P (E 0) - P (E 2) ≤ (103 / 6175) := by
                  have hb := hwidth 0 2 (by decide)
                  norm_num at hb
                  linarith
                have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                have hb2 := hnonneg 4 17 (by decide)
                have hb3 := hnonneg 17 18 (by decide)
                have hb4 := hnonneg 18 19 (by decide)
                have hb5 := hnonneg 19 24 (by decide)
                have hb6 := hnonneg 24 25 (by decide)
                have hb7 := hnonneg 25 30 (by decide)
                have hpcap : p ≤ (101 / 14820) := by linarith
                have hbound : ((2052055558499 / 24700000000000) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination (166666667 / 500000000) * hr0 +
                  (166666667 / 1000000000) * hr1 +
                  (166666667 / 500000000) * hr2 +
                  (83333333 / 250000000) * hb0 +
                  (83333333 / 250000000) * hb1 +
                  (1 / 500000000) * hb2 +
                  (41666667 / 125000000) * hb3 +
                  (1 / 500000000) * hb4 +
                  (1 / 500000000) * hb5 +
                  (1 / 500000000) * hb6 +
                  (1 / 500000000) * hb7 +
                  (333333333 / 500000000) * hpcap +
                  hbase +
                  hbound
              · rcases le_or_gt p (83 / 14820) with hsplit | hsplit
                · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (31 / 494) := by
                    have hc := hpair 15 15 (by norm_num [E]; linarith)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                  have hr1 : (P (E 16) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (31 / 494) := by
                    have hc := hpair 16 17 (by norm_num [E]; linarith)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                  have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (31 / 247) := by
                    have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (51 / 200) * a)
                      (by linarith) (by linarith) (by linarith) (by linarith)
                    linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                      hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                      hwindowAt 4 18 ((23 / 60 : ℝ) - (51 / 200) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                  have hb0 : P (E 0) - P (E 2) ≤ (62 / 3705) := by
                    have hb := hwidth 0 2 (by decide)
                    norm_num at hb
                    linarith
                  have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  have hb2 := hnonneg 4 16 (by decide)
                  have hb3 := hnonneg 16 17 (by decide)
                  have hb4 := hnonneg 17 18 (by decide)
                  have hb5 := hnonneg 18 19 (by decide)
                  have hb6 := hnonneg 19 24 (by decide)
                  have hb7 := hnonneg 24 25 (by decide)
                  have hb8 := hnonneg 25 30 (by decide)
                  have hpcap : p ≤ (83 / 14820) := by linarith
                  have hbound : ((152875000223 / 1852500000000) : ℝ) ≤ 1 / 12 := by norm_num
                  linear_combination (166666667 / 500000000) * hr0 +
                    (166666667 / 1000000000) * hr1 +
                    (166666667 / 500000000) * hr2 +
                    (83333333 / 250000000) * hb0 +
                    (83333333 / 250000000) * hb1 +
                    (1 / 500000000) * hb2 +
                    (166666669 / 1000000000) * hb3 +
                    (41666667 / 125000000) * hb4 +
                    (1 / 500000000) * hb5 +
                    (1 / 500000000) * hb6 +
                    (1 / 500000000) * hb7 +
                    (1 / 500000000) * hb8 +
                    (333333333 / 500000000) * hpcap +
                    hbase +
                    hbound
                · rcases le_or_gt w (83 / 14820) with hsplit | hsplit
                  · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (31 / 494) := by
                      have hc := hpair 15 15 (by norm_num [E]; linarith)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                    have hr1 : (P (E 16) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (31 / 494) := by
                      have hc := hpair 16 17 (by norm_num [E]; linarith)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                    have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (31 / 247) := by
                      have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (49 / 200) * a)
                        (by linarith) (by linarith) (by linarith) (by linarith)
                      linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                        hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                        hwindowAt 4 18 ((23 / 60 : ℝ) - (49 / 200) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                    have hb0 : P (E 0) - P (E 2) ≤ (62 / 3705) := by
                      have hb := hwidth 0 2 (by decide)
                      norm_num at hb
                      linarith
                    have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    have hb2 := hnonneg 4 16 (by decide)
                    have hb3 := hnonneg 16 17 (by decide)
                    have hb4 := hnonneg 17 18 (by decide)
                    have hb5 := hnonneg 18 20 (by decide)
                    have hb6 := hnonneg 20 24 (by decide)
                    have hb7 := hnonneg 24 25 (by decide)
                    have hb8 := hnonneg 25 30 (by decide)
                    have hpcap : p ≤ (83 / 14820) := by linarith
                    have hbound : ((152875000223 / 1852500000000) : ℝ) ≤ 1 / 12 := by norm_num
                    linear_combination (166666667 / 500000000) * hr0 +
                      (166666667 / 1000000000) * hr1 +
                      (166666667 / 500000000) * hr2 +
                      (83333333 / 250000000) * hb0 +
                      (83333333 / 250000000) * hb1 +
                      (1 / 500000000) * hb2 +
                      (166666669 / 1000000000) * hb3 +
                      (41666667 / 125000000) * hb4 +
                      (1 / 500000000) * hb5 +
                      (1 / 500000000) * hb6 +
                      (1 / 500000000) * hb7 +
                      (1 / 500000000) * hb8 +
                      (333333333 / 500000000) * hpcap +
                      hbase +
                      hbound
                  · rcases le_or_gt a (619 / 4940) with hsplit | hsplit
                    · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (619 / 9880) := by
                        have hc := hpair 15 15 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                      have hr1 : (P (E 16) - P (E 30) + p) + (P (E 16) - P (E 30) + p) ≤ (619 / 9880) := by
                        have hc := hpair 16 16 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 16 (by norm_num [E]; linarith)]
                      have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (619 / 4940) := by
                        have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (51 / 200) * a)
                          (by linarith) (by linarith) (by linarith) (by linarith)
                        linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                          hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                          hwindowAt 4 18 ((23 / 60 : ℝ) - (51 / 200) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                      have hb0 : P (E 0) - P (E 2) ≤ (619 / 37050) := by
                        have hb := hwidth 0 2 (by decide)
                        norm_num at hb
                        linarith
                      have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      have hb2 := hnonneg 4 16 (by decide)
                      have hb3 := hnonneg 16 17 (by decide)
                      have hb4 := hnonneg 17 18 (by decide)
                      have hb5 := hnonneg 18 20 (by decide)
                      have hb6 := hnonneg 20 24 (by decide)
                      have hb7 := hnonneg 24 25 (by decide)
                      have hb8 := hnonneg 25 30 (by decide)
                      have hpcap : p ≤ (101 / 14820) := by linarith
                      have hbound : ((12331166684357 / 148200000000000) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination (166666667 / 500000000) * hr0 +
                        (166666667 / 1000000000) * hr1 +
                        (166666667 / 500000000) * hr2 +
                        (83333333 / 250000000) * hb0 +
                        (83333333 / 250000000) * hb1 +
                        (1 / 500000000) * hb2 +
                        (41666667 / 125000000) * hb3 +
                        (41666667 / 125000000) * hb4 +
                        (1 / 500000000) * hb5 +
                        (1 / 500000000) * hb6 +
                        (1 / 500000000) * hb7 +
                        (1 / 500000000) * hb8 +
                        (333333333 / 500000000) * hpcap +
                        hbase +
                        hbound
                    · rcases le_or_gt p (23 / 3705) with hsplit | hsplit
                      · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (31 / 494) := by
                          have hc := hpair 15 15 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                        have hr1 : (P (E 16) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (31 / 494) := by
                          have hc := hpair 16 17 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                        have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (31 / 247) := by
                          have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (151 / 600) * a)
                            (by linarith) (by linarith) (by linarith) (by linarith)
                          linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                            hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                            hwindowAt 4 18 ((23 / 60 : ℝ) - (151 / 600) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                        have hb0 : P (E 0) - P (E 2) ≤ (62 / 3705) := by
                          have hb := hwidth 0 2 (by decide)
                          norm_num at hb
                          linarith
                        have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        have hb2 := hnonneg 4 16 (by decide)
                        have hb3 := hnonneg 16 17 (by decide)
                        have hb4 := hnonneg 17 18 (by decide)
                        have hb5 := hnonneg 18 20 (by decide)
                        have hb6 := hnonneg 20 24 (by decide)
                        have hb7 := hnonneg 24 25 (by decide)
                        have hb8 := hnonneg 25 30 (by decide)
                        have hpcap : p ≤ (23 / 3705) := by linarith
                        have hbound : ((614500000889 / 7410000000000) : ℝ) ≤ 1 / 12 := by norm_num
                        linear_combination (166666667 / 500000000) * hr0 +
                          (166666667 / 1000000000) * hr1 +
                          (166666667 / 500000000) * hr2 +
                          (83333333 / 250000000) * hb0 +
                          (83333333 / 250000000) * hb1 +
                          (1 / 500000000) * hb2 +
                          (166666669 / 1000000000) * hb3 +
                          (41666667 / 125000000) * hb4 +
                          (1 / 500000000) * hb5 +
                          (1 / 500000000) * hb6 +
                          (1 / 500000000) * hb7 +
                          (1 / 500000000) * hb8 +
                          (333333333 / 500000000) * hpcap +
                          hbase +
                          hbound
                      · rcases le_or_gt w (23 / 3705) with hsplit | hsplit
                        · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (31 / 494) := by
                            have hc := hpair 15 15 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                          have hr1 : (P (E 16) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (31 / 494) := by
                            have hc := hpair 16 17 (by norm_num [E]; linarith)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                          have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (31 / 247) := by
                            have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (37 / 150) * a)
                              (by linarith) (by linarith) (by linarith) (by linarith)
                            linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                              hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                              hwindowAt 4 18 ((23 / 60 : ℝ) - (37 / 150) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                          have hb0 : P (E 0) - P (E 2) ≤ (62 / 3705) := by
                            have hb := hwidth 0 2 (by decide)
                            norm_num at hb
                            linarith
                          have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          have hb2 := hnonneg 4 16 (by decide)
                          have hb3 := hnonneg 16 17 (by decide)
                          have hb4 := hnonneg 17 18 (by decide)
                          have hb5 := hnonneg 18 20 (by decide)
                          have hb6 := hnonneg 20 24 (by decide)
                          have hb7 := hnonneg 24 25 (by decide)
                          have hb8 := hnonneg 25 30 (by decide)
                          have hpcap : p ≤ (23 / 3705) := by linarith
                          have hbound : ((614500000889 / 7410000000000) : ℝ) ≤ 1 / 12 := by norm_num
                          linear_combination (166666667 / 500000000) * hr0 +
                            (166666667 / 1000000000) * hr1 +
                            (166666667 / 500000000) * hr2 +
                            (83333333 / 250000000) * hb0 +
                            (83333333 / 250000000) * hb1 +
                            (1 / 500000000) * hb2 +
                            (166666669 / 1000000000) * hb3 +
                            (41666667 / 125000000) * hb4 +
                            (1 / 500000000) * hb5 +
                            (1 / 500000000) * hb6 +
                            (1 / 500000000) * hb7 +
                            (1 / 500000000) * hb8 +
                            (333333333 / 500000000) * hpcap +
                            hbase +
                            hbound
                        · rcases le_or_gt a (1239 / 9880) with hsplit | hsplit
                          · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (1239 / 19760) := by
                              have hc := hpair 15 15 (by norm_num [E]; linarith)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                            have hr1 : (P (E 16) - P (E 30) + p) + (P (E 16) - P (E 30) + p) ≤ (1239 / 19760) := by
                              have hc := hpair 16 16 (by norm_num [E]; linarith)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 16 (by norm_num [E]; linarith)]
                            have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (1239 / 9880) := by
                              have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (151 / 600) * a)
                                (by linarith) (by linarith) (by linarith) (by linarith)
                              linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                                hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                                hwindowAt 4 18 ((23 / 60 : ℝ) - (151 / 600) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                            have hb0 : P (E 0) - P (E 2) ≤ (413 / 24700) := by
                              have hb := hwidth 0 2 (by decide)
                              norm_num at hb
                              linarith
                            have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                              (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                            have hb2 := hnonneg 4 16 (by decide)
                            have hb3 := hnonneg 16 17 (by decide)
                            have hb4 := hnonneg 17 18 (by decide)
                            have hb5 := hnonneg 18 20 (by decide)
                            have hb6 := hnonneg 20 24 (by decide)
                            have hb7 := hnonneg 24 25 (by decide)
                            have hb8 := hnonneg 25 30 (by decide)
                            have hpcap : p ≤ (101 / 14820) := by linarith
                            have hbound : ((8227055567359 / 98800000000000) : ℝ) ≤ 1 / 12 := by norm_num
                            linear_combination (166666667 / 500000000) * hr0 +
                              (166666667 / 1000000000) * hr1 +
                              (166666667 / 500000000) * hr2 +
                              (83333333 / 250000000) * hb0 +
                              (83333333 / 250000000) * hb1 +
                              (1 / 500000000) * hb2 +
                              (41666667 / 125000000) * hb3 +
                              (41666667 / 125000000) * hb4 +
                              (1 / 500000000) * hb5 +
                              (1 / 500000000) * hb6 +
                              (1 / 500000000) * hb7 +
                              (1 / 500000000) * hb8 +
                              (333333333 / 500000000) * hpcap +
                              hbase +
                              hbound
                          · rcases le_or_gt p (193 / 29640) with hsplit | hsplit
                            · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (31 / 494) := by
                                have hc := hpair 15 15 (by norm_num [E]; linarith)
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                              have hr1 : (P (E 16) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (31 / 494) := by
                                have hc := hpair 16 17 (by norm_num [E]; linarith)
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                              have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (31 / 247) := by
                                have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (151 / 600) * a)
                                  (by linarith) (by linarith) (by linarith) (by linarith)
                                linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                                  hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                                  hwindowAt 4 18 ((23 / 60 : ℝ) - (151 / 600) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                              have hb0 : P (E 0) - P (E 2) ≤ (62 / 3705) := by
                                have hb := hwidth 0 2 (by decide)
                                norm_num at hb
                                linarith
                              have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              have hb2 := hnonneg 4 16 (by decide)
                              have hb3 := hnonneg 16 17 (by decide)
                              have hb4 := hnonneg 17 18 (by decide)
                              have hb5 := hnonneg 18 20 (by decide)
                              have hb6 := hnonneg 20 24 (by decide)
                              have hb7 := hnonneg 24 25 (by decide)
                              have hb8 := hnonneg 25 30 (by decide)
                              have hpcap : p ≤ (193 / 29640) := by linarith
                              have hbound : ((49280000071 / 592800000000) : ℝ) ≤ 1 / 12 := by norm_num
                              linear_combination (166666667 / 500000000) * hr0 +
                                (166666667 / 1000000000) * hr1 +
                                (166666667 / 500000000) * hr2 +
                                (83333333 / 250000000) * hb0 +
                                (83333333 / 250000000) * hb1 +
                                (1 / 500000000) * hb2 +
                                (166666669 / 1000000000) * hb3 +
                                (41666667 / 125000000) * hb4 +
                                (1 / 500000000) * hb5 +
                                (1 / 500000000) * hb6 +
                                (1 / 500000000) * hb7 +
                                (1 / 500000000) * hb8 +
                                (333333333 / 500000000) * hpcap +
                                hbase +
                                hbound
                            · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (31 / 494) := by
                                have hc := hpair 5 20 (by norm_num [E]; linarith)
                                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                                linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
                              have hb0 : P (E 0) - P (E 2) ≤ (62 / 3705) := by
                                have hb := hwidth 0 2 (by decide)
                                norm_num at hb
                                linarith
                              have hb1 := hforbid 1 5 2 5 (by decide) (by decide)
                                (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                              have hbound : ((31 / 390) : ℝ) ≤ 1 / 12 := by norm_num
                              linear_combination 1 * hr0 +
                                1 * hb0 +
                                1 * hb1 +
                                hbase +
                                hbound
            · rcases le_or_gt a (309 / 2470) with hsplit | hsplit
              · rcases le_or_gt p (83 / 14820) with hsplit | hsplit
                · rcases le_or_gt w (119 / 14820) with hsplit | hsplit
                  · rcases le_or_gt a (617 / 4940) with hsplit | hsplit
                    · have hr0 : (P (E 4) - P (E 19)) + (P (E 21) - P (E 30) + p) ≤ (617 / 9880) := by
                        have hc := hpair 4 21 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 4 19 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                      have hr1 : P (E 1) - P (E 4) ≤ (109 / 39520) := by
                        have hr := hreflect 5 1 4 (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith
                      have hb0 : P (E 0) - P (E 1) ≤ (617 / 74100) := by
                        have hb := hwidth 0 1 (by decide)
                        norm_num at hb
                        linarith
                      have hb1 := hforbid 1 6 19 20 (by decide) (by decide)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      have hb2 : P (E 20) - P (E 21) ≤ (617 / 74100) := by
                        have hb := hwidth 20 21 (by decide)
                        norm_num at hb
                        linarith
                      have hbound : ((48527 / 592800) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination 1 * hr0 +
                        1 * hr1 +
                        1 * hb0 +
                        1 * hb1 +
                        1 * hb2 +
                        hbase +
                        hbound
                    · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (309 / 4940) := by
                        have hc := hpair 5 20 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
                      have hr1 : P (E 2) - P (E 5) ≤ (3 / 1040) := by
                        have hr := hreflect 5 2 5 (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith
                      have hb0 : P (E 0) - P (E 2) ≤ (103 / 6175) := by
                        have hb := hwidth 0 2 (by decide)
                        norm_num at hb
                        linarith
                      have hbound : ((427 / 5200) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination 1 * hr0 +
                        1 * hr1 +
                        1 * hb0 +
                        hbase +
                        hbound
                  · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (309 / 4940) := by
                      have hc := hpair 5 20 (by norm_num [E]; linarith)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
                    have hb0 : P (E 0) - P (E 2) ≤ (103 / 6175) := by
                      have hb := hwidth 0 2 (by decide)
                      norm_num at hb
                      linarith
                    have hb1 := hforbid 1 5 2 5 (by decide) (by decide)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    have hbound : ((103 / 1300) : ℝ) ≤ 1 / 12 := by norm_num
                    linear_combination 1 * hr0 +
                      1 * hb0 +
                      1 * hb1 +
                      hbase +
                      hbound
                · rcases le_or_gt w (119 / 14820) with hsplit | hsplit
                  · rcases le_or_gt a (617 / 4940) with hsplit | hsplit
                    · have hr0 : (P (E 4) - P (E 19)) + (P (E 21) - P (E 30) + p) ≤ (617 / 9880) := by
                        have hc := hpair 4 21 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 4 19 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                      have hr1 : (P (E 6) - P (E 21)) + (P (E 19) - P (E 30) + p) ≤ (617 / 9880) := by
                        have hc := hpair 6 19 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 6 21 (by decide), hwindowDonor 19 (by norm_num [E]; linarith)]
                      have hr2 : P (E 1) - P (E 4) ≤ (3 / 1235) := by
                        have hr := hreflect 5 1 4 (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith
                      have hb0 : P (E 0) - P (E 1) ≤ (617 / 74100) := by
                        have hb := hwidth 0 1 (by decide)
                        norm_num at hb
                        linarith
                      have hb1 : P (E 4) - P (E 6) ≤ (617 / 37050) := by
                        have hb := hwidth 4 6 (by decide)
                        norm_num at hb
                        linarith
                      have hbound : ((12083 / 148200) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination (1 / 2) * hr0 +
                        (1 / 2) * hr1 +
                        1 * hr2 +
                        1 * hb0 +
                        (1 / 2) * hb1 +
                        hbase +
                        hbound
                    · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (309 / 4940) := by
                        have hc := hpair 5 20 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
                      have hr1 : P (E 2) - P (E 5) ≤ (3 / 1235) := by
                        have hr := hreflect 5 2 5 (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith
                      have hb0 : P (E 0) - P (E 2) ≤ (103 / 6175) := by
                        have hb := hwidth 0 2 (by decide)
                        norm_num at hb
                        linarith
                      have hbound : ((2017 / 24700) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination 1 * hr0 +
                        1 * hr1 +
                        1 * hb0 +
                        hbase +
                        hbound
                  · have hr0 : (P (E 4) - P (E 19)) + (P (E 21) - P (E 30) + p) ≤ (309 / 4940) := by
                      have hc := hpair 4 21 (by norm_num [E]; linarith)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith [hwindow 4 19 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                    have hb0 : P (E 0) - P (E 2) ≤ (103 / 6175) := by
                      have hb := hwidth 0 2 (by decide)
                      norm_num at hb
                      linarith
                    have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    have hb2 := hforbid 1 6 19 21 (by decide) (by decide)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    have hbound : ((103 / 1300) : ℝ) ≤ 1 / 12 := by norm_num
                    linear_combination 1 * hr0 +
                      1 * hb0 +
                      1 * hb1 +
                      1 * hb2 +
                      hbase +
                      hbound
              · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (31 / 494) := by
                  have hc := hpair 5 20 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
                have hr1 : P (E 2) - P (E 5) ≤ (3 / 1040) := by
                  have hr := hreflect 5 2 5 (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith
                have hb0 : P (E 0) - P (E 2) ≤ (62 / 3705) := by
                  have hb := hwidth 0 2 (by decide)
                  norm_num at hb
                  linarith
                have hbound : ((257 / 3120) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination 1 * hr0 +
                  1 * hr1 +
                  1 * hb0 +
                  hbase +
                  hbound
          · rcases le_or_gt w (101 / 14820) with hsplit | hsplit
            · rcases le_or_gt a (309 / 2470) with hsplit | hsplit
              · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (309 / 4940) := by
                  have hc := hpair 15 15 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                have hr1 : (P (E 15) - P (E 30)) + (P (E 17) - P (E 30) + p) ≤ (309 / 4940) := by
                  have hc := hpair 15 17 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 15 30 (by decide), hwindowDonor 17 (by norm_num [E]; linarith)]
                have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (309 / 2470) := by
                  have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (31 / 120) * a)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                  linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                    hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                    hwindowAt 4 18 ((23 / 60 : ℝ) - (31 / 120) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                have hb0 : P (E 0) - P (E 2) ≤ (103 / 6175) := by
                  have hb := hwidth 0 2 (by decide)
                  norm_num at hb
                  linarith
                have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                have hb2 := hnonneg 4 17 (by decide)
                have hb3 := hnonneg 17 18 (by decide)
                have hb4 := hnonneg 18 20 (by decide)
                have hb5 := hnonneg 20 24 (by decide)
                have hb6 := hnonneg 24 25 (by decide)
                have hb7 := hnonneg 25 30 (by decide)
                have hpcap : p ≤ (101 / 14820) := by linarith
                have hbound : ((2052055558499 / 24700000000000) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination (166666667 / 1000000000) * hr0 +
                  (166666667 / 500000000) * hr1 +
                  (166666667 / 500000000) * hr2 +
                  (83333333 / 250000000) * hb0 +
                  (83333333 / 250000000) * hb1 +
                  (1 / 500000000) * hb2 +
                  (41666667 / 125000000) * hb3 +
                  (1 / 500000000) * hb4 +
                  (1 / 500000000) * hb5 +
                  (1 / 500000000) * hb6 +
                  (1 / 500000000) * hb7 +
                  (333333333 / 500000000) * hpcap +
                  hbase +
                  hbound
              · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (31 / 494) := by
                  have hc := hpair 5 20 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
                have hb0 : P (E 0) - P (E 2) ≤ (62 / 3705) := by
                  have hb := hwidth 0 2 (by decide)
                  norm_num at hb
                  linarith
                have hb1 := hforbid 1 5 2 5 (by decide) (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                have hbound : ((31 / 390) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination 1 * hr0 +
                  1 * hb0 +
                  1 * hb1 +
                  hbase +
                  hbound
            · rcases le_or_gt a (309 / 2470) with hsplit | hsplit
              · rcases le_or_gt p (119 / 14820) with hsplit | hsplit
                · rcases le_or_gt w (119 / 14820) with hsplit | hsplit
                  · rcases le_or_gt a (617 / 4940) with hsplit | hsplit
                    · have hr0 : (P (E 4) - P (E 19)) + (P (E 21) - P (E 30) + p) ≤ (617 / 9880) := by
                        have hc := hpair 4 21 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 4 19 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                      have hr1 : (P (E 6) - P (E 21)) + (P (E 19) - P (E 30) + p) ≤ (617 / 9880) := by
                        have hc := hpair 6 19 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 6 21 (by decide), hwindowDonor 19 (by norm_num [E]; linarith)]
                      have hr2 : P (E 1) - P (E 4) ≤ (3 / 2470) := by
                        have hr := hreflect 5 1 4 (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith
                      have hb0 : P (E 0) - P (E 1) ≤ (617 / 74100) := by
                        have hb := hwidth 0 1 (by decide)
                        norm_num at hb
                        linarith
                      have hb1 : P (E 4) - P (E 6) ≤ (617 / 37050) := by
                        have hb := hwidth 4 6 (by decide)
                        norm_num at hb
                        linarith
                      have hbound : ((11903 / 148200) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination (1 / 2) * hr0 +
                        (1 / 2) * hr1 +
                        1 * hr2 +
                        1 * hb0 +
                        (1 / 2) * hb1 +
                        hbase +
                        hbound
                    · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (309 / 4940) := by
                        have hc := hpair 5 20 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
                      have hb0 : P (E 0) - P (E 2) ≤ (103 / 6175) := by
                        have hb := hwidth 0 2 (by decide)
                        norm_num at hb
                        linarith
                      have hb1 := hforbid 1 5 2 5 (by decide) (by decide)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      have hbound : ((103 / 1300) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination 1 * hr0 +
                        1 * hb0 +
                        1 * hb1 +
                        hbase +
                        hbound
                  · have hr0 : (P (E 4) - P (E 19)) + (P (E 21) - P (E 30) + p) ≤ (309 / 4940) := by
                      have hc := hpair 4 21 (by norm_num [E]; linarith)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith [hwindow 4 19 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                    have hb0 : P (E 0) - P (E 2) ≤ (103 / 6175) := by
                      have hb := hwidth 0 2 (by decide)
                      norm_num at hb
                      linarith
                    have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    have hb2 := hforbid 1 6 19 21 (by decide) (by decide)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    have hbound : ((103 / 1300) : ℝ) ≤ 1 / 12 := by norm_num
                    linear_combination 1 * hr0 +
                      1 * hb0 +
                      1 * hb1 +
                      1 * hb2 +
                      hbase +
                      hbound
                · have hr0 : (P (E 4) - P (E 19)) + (P (E 21) - P (E 30) + p) ≤ (309 / 4940) := by
                    have hc := hpair 4 21 (by norm_num [E]; linarith)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith [hwindow 4 19 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
                  have hb0 : P (E 0) - P (E 2) ≤ (103 / 6175) := by
                    have hb := hwidth 0 2 (by decide)
                    norm_num at hb
                    linarith
                  have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  have hb2 := hforbid 1 6 19 21 (by decide) (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  have hbound : ((103 / 1300) : ℝ) ≤ 1 / 12 := by norm_num
                  linear_combination 1 * hr0 +
                    1 * hb0 +
                    1 * hb1 +
                    1 * hb2 +
                    hbase +
                    hbound
              · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (31 / 494) := by
                  have hc := hpair 5 20 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
                have hb0 : P (E 0) - P (E 2) ≤ (62 / 3705) := by
                  have hb := hwidth 0 2 (by decide)
                  norm_num at hb
                  linarith
                have hb1 := hforbid 1 5 2 5 (by decide) (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                have hbound : ((31 / 390) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination 1 * hr0 +
                  1 * hb0 +
                  1 * hb1 +
                  hbase +
                  hbound
        · rcases le_or_gt p (101 / 14820) with hsplit | hsplit
          · rcases le_or_gt w (101 / 14820) with hsplit | hsplit
            · rcases le_or_gt a (311 / 2470) with hsplit | hsplit
              · rcases le_or_gt p (83 / 14820) with hsplit | hsplit
                · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (311 / 4940) := by
                    have hc := hpair 15 15 (by norm_num [E]; linarith)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                  have hr1 : (P (E 16) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (311 / 4940) := by
                    have hc := hpair 16 17 (by norm_num [E]; linarith)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                  have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (311 / 2470) := by
                    have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (1 / 4) * a)
                      (by linarith) (by linarith) (by linarith) (by linarith)
                    linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                      hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                      hwindowAt 4 18 ((23 / 60 : ℝ) - (1 / 4) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                  have hb0 : P (E 0) - P (E 2) ≤ (311 / 18525) := by
                    have hb := hwidth 0 2 (by decide)
                    norm_num at hb
                    linarith
                  have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  have hb2 := hnonneg 4 16 (by decide)
                  have hb3 := hnonneg 16 17 (by decide)
                  have hb4 := hnonneg 17 18 (by decide)
                  have hb5 := hnonneg 18 19 (by decide)
                  have hb6 := hnonneg 19 30 (by decide)
                  have hpcap : p ≤ (83 / 14820) := by linarith
                  have hbound : ((6133833342283 / 74100000000000) : ℝ) ≤ 1 / 12 := by norm_num
                  linear_combination (166666667 / 500000000) * hr0 +
                    (166666667 / 1000000000) * hr1 +
                    (166666667 / 500000000) * hr2 +
                    (83333333 / 250000000) * hb0 +
                    (83333333 / 250000000) * hb1 +
                    (1 / 500000000) * hb2 +
                    (166666669 / 1000000000) * hb3 +
                    (41666667 / 125000000) * hb4 +
                    (1 / 500000000) * hb5 +
                    (1 / 500000000) * hb6 +
                    (333333333 / 500000000) * hpcap +
                    hbase +
                    hbound
                · rcases le_or_gt w (83 / 14820) with hsplit | hsplit
                  · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (311 / 4940) := by
                      have hc := hpair 15 15 (by norm_num [E]; linarith)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                    have hr1 : (P (E 16) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (311 / 4940) := by
                      have hc := hpair 16 17 (by norm_num [E]; linarith)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                    have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (311 / 2470) := by
                      have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (6 / 25) * a)
                        (by linarith) (by linarith) (by linarith) (by linarith)
                      linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                        hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                        hwindowAt 4 18 ((23 / 60 : ℝ) - (6 / 25) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                    have hb0 : P (E 0) - P (E 2) ≤ (311 / 18525) := by
                      have hb := hwidth 0 2 (by decide)
                      norm_num at hb
                      linarith
                    have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                      (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                    have hb2 := hnonneg 4 16 (by decide)
                    have hb3 := hnonneg 16 17 (by decide)
                    have hb4 := hnonneg 17 18 (by decide)
                    have hb5 := hnonneg 18 20 (by decide)
                    have hb6 := hnonneg 20 24 (by decide)
                    have hb7 := hnonneg 24 25 (by decide)
                    have hb8 := hnonneg 25 30 (by decide)
                    have hpcap : p ≤ (83 / 14820) := by linarith
                    have hbound : ((6133833342283 / 74100000000000) : ℝ) ≤ 1 / 12 := by norm_num
                    linear_combination (166666667 / 500000000) * hr0 +
                      (166666667 / 1000000000) * hr1 +
                      (166666667 / 500000000) * hr2 +
                      (83333333 / 250000000) * hb0 +
                      (83333333 / 250000000) * hb1 +
                      (1 / 500000000) * hb2 +
                      (166666669 / 1000000000) * hb3 +
                      (41666667 / 125000000) * hb4 +
                      (1 / 500000000) * hb5 +
                      (1 / 500000000) * hb6 +
                      (1 / 500000000) * hb7 +
                      (1 / 500000000) * hb8 +
                      (333333333 / 500000000) * hpcap +
                      hbase +
                      hbound
                  · rcases le_or_gt a (621 / 4940) with hsplit | hsplit
                    · rcases le_or_gt p (23 / 3705) with hsplit | hsplit
                      · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (621 / 9880) := by
                          have hc := hpair 15 15 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                        have hr1 : (P (E 16) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (621 / 9880) := by
                          have hc := hpair 16 17 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                        have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (621 / 4940) := by
                          have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (1 / 4) * a)
                            (by linarith) (by linarith) (by linarith) (by linarith)
                          linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                            hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                            hwindowAt 4 18 ((23 / 60 : ℝ) - (1 / 4) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                        have hb0 : P (E 0) - P (E 2) ≤ (207 / 12350) := by
                          have hb := hwidth 0 2 (by decide)
                          norm_num at hb
                          linarith
                        have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        have hb2 := hnonneg 4 16 (by decide)
                        have hb3 := hnonneg 16 17 (by decide)
                        have hb4 := hnonneg 17 18 (by decide)
                        have hb5 := hnonneg 18 20 (by decide)
                        have hb6 := hnonneg 20 24 (by decide)
                        have hb7 := hnonneg 24 25 (by decide)
                        have hb8 := hnonneg 25 30 (by decide)
                        have hpcap : p ≤ (23 / 3705) := by linarith
                        have hbound : ((4102944450381 / 49400000000000) : ℝ) ≤ 1 / 12 := by norm_num
                        linear_combination (166666667 / 500000000) * hr0 +
                          (166666667 / 1000000000) * hr1 +
                          (166666667 / 500000000) * hr2 +
                          (83333333 / 250000000) * hb0 +
                          (83333333 / 250000000) * hb1 +
                          (1 / 500000000) * hb2 +
                          (166666669 / 1000000000) * hb3 +
                          (41666667 / 125000000) * hb4 +
                          (1 / 500000000) * hb5 +
                          (1 / 500000000) * hb6 +
                          (1 / 500000000) * hb7 +
                          (1 / 500000000) * hb8 +
                          (333333333 / 500000000) * hpcap +
                          hbase +
                          hbound
                      · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (621 / 9880) := by
                          have hc := hpair 5 20 (by norm_num [E]; linarith)
                            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                          linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
                        have hb0 : P (E 0) - P (E 2) ≤ (207 / 12350) := by
                          have hb := hwidth 0 2 (by decide)
                          norm_num at hb
                          linarith
                        have hb1 := hforbid 1 5 2 5 (by decide) (by decide)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        have hbound : ((207 / 2600) : ℝ) ≤ 1 / 12 := by norm_num
                        linear_combination 1 * hr0 +
                          1 * hb0 +
                          1 * hb1 +
                          hbase +
                          hbound
                    · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (311 / 4940) := by
                        have hc := hpair 15 15 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                      have hr1 : (P (E 16) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (311 / 4940) := by
                        have hc := hpair 16 17 (by norm_num [E]; linarith)
                          (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                        linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                      have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (311 / 2470) := by
                        have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (73 / 300) * a)
                          (by linarith) (by linarith) (by linarith) (by linarith)
                        linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                          hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                          hwindowAt 4 18 ((23 / 60 : ℝ) - (73 / 300) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                      have hb0 : P (E 0) - P (E 2) ≤ (311 / 18525) := by
                        have hb := hwidth 0 2 (by decide)
                        norm_num at hb
                        linarith
                      have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                        (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                      have hb2 := hnonneg 4 16 (by decide)
                      have hb3 := hnonneg 16 17 (by decide)
                      have hb4 := hnonneg 17 18 (by decide)
                      have hb5 := hnonneg 18 20 (by decide)
                      have hb6 := hnonneg 20 24 (by decide)
                      have hb7 := hnonneg 24 25 (by decide)
                      have hb8 := hnonneg 25 30 (by decide)
                      have hpcap : p ≤ (23 / 3705) := by linarith
                      have hbound : ((6163833342253 / 74100000000000) : ℝ) ≤ 1 / 12 := by norm_num
                      linear_combination (166666667 / 500000000) * hr0 +
                        (166666667 / 1000000000) * hr1 +
                        (166666667 / 500000000) * hr2 +
                        (83333333 / 250000000) * hb0 +
                        (83333333 / 250000000) * hb1 +
                        (1 / 500000000) * hb2 +
                        (166666669 / 1000000000) * hb3 +
                        (41666667 / 125000000) * hb4 +
                        (1 / 500000000) * hb5 +
                        (1 / 500000000) * hb6 +
                        (1 / 500000000) * hb7 +
                        (1 / 500000000) * hb8 +
                        (333333333 / 500000000) * hpcap +
                        hbase +
                        hbound
              · have hr0 : (P (E 15) - P (E 30)) + (P (E 15) - P (E 30)) ≤ (6 / 95) := by
                  have hc := hpair 15 15 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindow 15 30 (by decide), hwindow 15 30 (by decide)]
                have hr1 : (P (E 16) - P (E 30) + p) + (P (E 17) - P (E 30) + p) ≤ (6 / 95) := by
                  have hc := hpair 16 17 (by norm_num [E]; linarith)
                    (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                  linarith [hwindowDonor 16 (by norm_num [E]; linarith), hwindowDonor 17 (by norm_num [E]; linarith)]
                have hr2 : (P (E 0) - P (E 15)) + (P (E 0) - P (E 15)) + (P (E 4) - P (E 18)) ≤ (12 / 95) := by
                  have hc := htriple ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - 0 * a) ((23 / 60 : ℝ) - (71 / 300) * a)
                    (by linarith) (by linarith) (by linarith) (by linarith)
                  linarith [hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                    hwindowAt 0 15 ((23 / 60 : ℝ) - 0 * a) (by norm_num [E]) (by norm_num [E]),
                    hwindowAt 4 18 ((23 / 60 : ℝ) - (71 / 300) * a) (by norm_num [E]; linarith) (by norm_num [E]; linarith)]
                have hb0 : P (E 0) - P (E 2) ≤ (8 / 475) := by
                  have hb := hwidth 0 2 (by decide)
                  norm_num at hb
                  linarith
                have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                have hb2 := hnonneg 4 16 (by decide)
                have hb3 := hnonneg 16 17 (by decide)
                have hb4 := hnonneg 17 18 (by decide)
                have hb5 := hnonneg 18 19 (by decide)
                have hb6 := hnonneg 19 30 (by decide)
                have hpcap : p ≤ (83 / 14820) := by linarith
                have hbound : ((1025444445941 / 12350000000000) : ℝ) ≤ 1 / 12 := by norm_num
                linear_combination (166666667 / 500000000) * hr0 +
                  (166666667 / 1000000000) * hr1 +
                  (166666667 / 500000000) * hr2 +
                  (83333333 / 250000000) * hb0 +
                  (83333333 / 250000000) * hb1 +
                  (1 / 500000000) * hb2 +
                  (166666669 / 1000000000) * hb3 +
                  (41666667 / 125000000) * hb4 +
                  (1 / 500000000) * hb5 +
                  (1 / 500000000) * hb6 +
                  (333333333 / 500000000) * hpcap +
                  hbase +
                  hbound
            · have hr0 : (P (E 5) - P (E 20)) + (P (E 20) - P (E 30) + p) ≤ (6 / 95) := by
                have hc := hpair 5 20 (by norm_num [E]; linarith)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith [hwindow 5 20 (by decide), hwindowDonor 20 (by norm_num [E]; linarith)]
              have hr1 : P (E 2) - P (E 5) ≤ (1 / 520) := by
                have hr := hreflect 5 2 5 (by decide)
                  (by norm_num [E]; linarith) (by norm_num [E]; linarith)
                linarith
              have hb0 : P (E 0) - P (E 2) ≤ (8 / 475) := by
                have hb := hwidth 0 2 (by decide)
                norm_num at hb
                linarith
              have hbound : ((213 / 2600) : ℝ) ≤ 1 / 12 := by norm_num
              linear_combination 1 * hr0 +
                1 * hr1 +
                1 * hb0 +
                hbase +
                hbound
          · have hr0 : (P (E 4) - P (E 19)) + (P (E 21) - P (E 30) + p) ≤ (6 / 95) := by
              have hc := hpair 4 21 (by norm_num [E]; linarith)
                (by norm_num [E]; linarith) (by norm_num [E]; linarith)
              linarith [hwindow 4 19 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
            have hb0 : P (E 0) - P (E 2) ≤ (8 / 475) := by
              have hb := hwidth 0 2 (by decide)
              norm_num at hb
              linarith
            have hb1 := hforbid 1 5 2 4 (by decide) (by decide)
              (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
            have hb2 := hforbid 1 6 19 21 (by decide) (by decide)
              (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
            have hbound : ((2 / 25) : ℝ) ≤ 1 / 12 := by norm_num
            linear_combination 1 * hr0 +
              1 * hb0 +
              1 * hb1 +
              1 * hb2 +
              hbase +
              hbound
      · have hr0 : (P (E 4) - P (E 19)) + (P (E 21) - P (E 30) + p) ≤ (6 / 95) := by
          have hc := hpair 4 21 (by norm_num [E]; linarith)
            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
          linarith [hwindow 4 19 (by decide), hwindowDonor 21 (by norm_num [E]; linarith)]
        have hr1 : P (E 1) - P (E 6) ≤ (1 / 260) := by
          have hr := hreflect 5 1 6 (by decide)
            (by norm_num [E]; linarith) (by norm_num [E]; linarith)
          linarith
        have hb0 : P (E 0) - P (E 1) ≤ (4 / 475) := by
          have hb := hwidth 0 1 (by decide)
          norm_num at hb
          linarith
        have hb1 := hnonneg 4 5 (by decide)
        have hb2 := hnonneg 5 6 (by decide)
        have hb3 := hforbid 1 6 19 21 (by decide) (by decide)
          (by norm_num [E]; linarith) (by norm_num [E]; linarith) (by norm_num [E]; linarith)
        have hbound : ((1863 / 24700) : ℝ) ≤ 1 / 12 := by norm_num
        linear_combination 1 * hr0 +
          1 * hr1 +
          1 * hb0 +
          1 * hb1 +
          1 * hb2 +
          1 * hb3 +
          hbase +
          hbound
    · exact (hfillTarget 8 (by decide) (by norm_num; linarith) (by norm_num; linarith)).elim

end Erdos361.Row4
