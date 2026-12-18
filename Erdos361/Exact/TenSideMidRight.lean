module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidRightChecks
import all Erdos361.UpperBound.Rows.Row26.G27ShortPowers
import all Erdos361.UpperBound.Rows.Row26.G27ShellGates
import Erdos361.UpperBound.Rows.Row26.G27Terminal
import Erdos361.UpperBound.Rows.T5b.MixedSix
import Erdos361.UpperBound.Rows.T5b.PureSix
import Erdos361.UpperBound.Rows.T5b.Removed
import Erdos361.UpperBound.Rows.T5b.Reverse
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short prefixes on the order-thirteen ramp above seven twenty-thirds

The mass exceeds the fixed thresholds at both sampling cutoffs.
The power estimates therefore still apply at equality. Strict Lev
scores then exclude the five-window and four-window ranges.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared G27 Certificates Certificates.LevBranches

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem right_five_windows {lo hi rate : NQ}
    (hcheck : (g27ShortFive lo hi rate).strictBox.extraOK = true ∧
      ∀ d ∈ List.range' 1 15, (g27ShortFive lo hi rate).strictBox.stepOK d = true)
    (D : TenSideMidRamp U S P a s) (hs : 7 / 23 < s)
    (hlo : (1 / 25 : ℝ) ≤ lo.val) (ha₀ : (lo.val : ℝ) ≤ a) (ha₁ : a ≤ hi.val)
    (hau : a ≤ 43 / 1000)
    (hseven : windowMass P a (s - 4 * a) ≤ ((rate.val : ℝ) - 1) * a) : False := by
  have hs₁ := D.hu.le
  have hpair : WindowPairCapUpTo P a s := fun u v h₁ _ h₂ _ => D.hp u v h₁ h₂
  have ha := hlo.trans ha₀
  have hfour := reverseWindowsUpTo D.hP.toIsProfile (by linarith : 0 ≤ a) (by linarith) hpair s 4
    le_rfl (by linarith) (by norm_num; linarith)
  rw [sum_windowMass_range] at hfour
  norm_num at hfour
  rw [windowMass, show s - 4 * a - a = s - 5 * a by ring] at hseven
  have htop : (g27ShortFive lo hi rate).top s a = s - 5 * a := by
    norm_num [g27ShortFive, Box.top, val_nat, neg, SQ.val_negate, SQ.val_ofNat]
    exact (sub_eq_add_neg _ _).symm
  have h := T5b.levScoreStrict hcheck.1 hcheck.2
    (by change 1 ≤ (24 + 1 : ℝ) * lo.val; linarith) rfl D.hP (D.hS.mono fun _ hn => hn.1)
    (by simpa [g27ShortFive, NQ.val_ofFrac] using hs.le)
    (by simpa [g27ShortFive, NQ.val_ofFrac] using hs₁)
    ha₀ ha₁ (by simp [g27ShortFive]) (by rw [htop]; linarith) (fun _ => by rw [htop]; linarith)
  rw [htop] at h
  norm_num [g27ShortFive, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  linarith only [D.hm, h, hfour, hseven]

/-- Trimming the top three windows leaves the same five-window
prefix. Its score absorbs the loss at the top. -/
private theorem right_five_trim (D : TenSideMidRamp U S P a s) (hs : 7 / 23 < s)
    (ha₀ : 43 / 1000 ≤ a) (ha₁ : a ≤ (4 * s - 1) / 5)
    (h7 : windowMass P a (s - 4 * a) ≤ (37 / 250) * a) : False := by
  have hP := D.hP
  have hs₀ := hs.le
  have hs₁ := D.hu.le
  have hD := D.hS.mono fun _ hn => hn.1
  have hau : a ≤ 2 / 45 := by linarith
  have hpair : WindowPairCapUpTo P a s := fun u v h₁ _ h₂ _ => D.hp u v h₁ h₂
  have h420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    D.hS.mono fun _ hn => ⟨(by decide : 420 ∣ 4620).trans hn.1, hn.2⟩
  have hbench : 27 / 500 < P (7 / 23) := by
    linarith only [D.hm, D.hu, profile_sub_le hP.toIsProfile hs₀]
  have h64 : 2 * windowMass P a (s - 3 * a) + windowMass P a (s - 4 * a) ≤ 14 / 25 * a := by
    refine T5b.mixedSixGate_of_widths shortMixed_ok hP h420 (by linarith) ?_
      (by linarith) (by linarith) (by linarith) (by linarith)
    intro e he
    have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
    norm_num [shortMixedTotal, NQ.val_ofFrac, Nat.cast_mul]
    linarith only [mul_lt_mul_of_pos_left hbench he']
  let δ := s - 1 / 4 - 5 * a / 4
  have hδ : 0 ≤ δ := by dsimp [δ]; linarith
  have hthree := reverseWindowsUpTo hP.toIsProfile (by linarith : 0 ≤ a)
    (by linarith) hpair (s - δ) 3
    (by linarith) (by dsimp [δ]; linarith) (by dsimp [δ]; norm_num; linarith)
  rw [sum_windowMass_range] at hthree
  norm_num at hthree
  have htrim := profile_sub_le hP.toIsProfile (show s - δ ≤ s by linarith)
  have hrest := profile_monotone hP.toIsProfile (show s - δ - 3 * a ≤ s - 3 * a by linarith)
  simp only [windowMass, show s - 3 * a - a = s - 4 * a by ring,
    show s - 4 * a - a = s - 5 * a by ring] at h64 h7
  have hscore : P s ≤ 138 / 125 * a + δ + P (s - 5 * a) := by linarith
  have htop : g27ShortMixed.top s a = s - 5 * a := by
    norm_num [g27ShortMixed, Box.top, val_nat, neg, SQ.val_negate, SQ.val_ofNat]
    exact (sub_eq_add_neg _ _).symm
  have h := T5b.levScoreStrict g27ShortMixed_strict.1 g27ShortMixed_strict.2
    (by norm_num [g27ShortMixed, NQ.val_ofFrac]) rfl hP hD
    (by simpa [g27ShortMixed, NQ.val_ofFrac] using hs₀)
    (by simpa [g27ShortMixed, NQ.val_ofFrac] using hs₁)
    (by simpa [g27ShortMixed, NQ.val_ofFrac] using ha₀)
    (by simpa [g27ShortMixed, NQ.val_ofFrac] using hau)
    (by
      intro r hr b p
      simp only [g27ShortMixed, List.mem_singleton] at hr
      subst r
      rw [row_holds]
      norm_num [neg, SQ.val_ofNQ, SQ.val_negate, SQ.val_ofNat, NQ.val_ofFrac, val_nat]
      linarith)
    (by rw [htop]; linarith) (by simp [g27ShortMixed])
  rw [htop] at h
  norm_num [g27ShortMixed, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  dsimp [δ] at hscore
  linarith only [hscore, h, D.hm]

private theorem right_short (D : TenSideMidRamp U S P a s) (hs : 7 / 23 < s)
    (ha₁ : a ≤ (4 * s - 1) / 5) (hbench : 33 / 598 < P (11 / 36)) : False := by
  have hs₁ := D.hu.le
  have ha₀ := D.ha.le
  rcases le_total a (43 / 1050) with ha | ha
  · have h7 : windowMass P a (s - 4 * a) ≤ 4 / 25 * a := by
      have h := T5b.sevenfoldGate shortSevenEarly_ok D.hP D.hS
        (by norm_num [shortSevenEarly, NQ.val_ofFrac]; linarith)
        (by norm_num [shortSevenEarly, NQ.val_ofFrac]; linarith)
        (by simpa [shortSevenEarly, NQ.val_ofFrac] using hbench)
        (by linarith : 0 ≤ s - 4 * a) (by norm_num [shortSevenEarly, NQ.val_ofFrac]; linarith)
        (by linarith) (fun _ _ _ he => by simp [shortSevenEarly] at he)
      norm_num [shortSevenEarly] at h
      linarith
    exact right_five_windows (lo := NQ.ofFrac 1 25) (hi := NQ.ofFrac 43 1050)
      (rate := NQ.ofFrac 29 25) g27ShortEarly_strict D hs
      (by norm_num [NQ.val_ofFrac]) (by simpa [NQ.val_ofFrac] using ha₀)
      (by simpa [NQ.val_ofFrac] using ha) (by linarith) (by norm_num [NQ.val_ofFrac]; exact h7)
  rcases le_total a (21 / 500) with ha' | ha'
  · have h7 : windowMass P a (s - 4 * a) ≤ 3 / 20 * a := by
      have h := T5b.sevenfoldGateRemoved shortSevenMiddle_ok D.hP D.hS
        (by norm_num [shortSevenMiddle, NQ.val_ofFrac]; linarith)
        (by norm_num [shortSevenMiddle, NQ.val_ofFrac]; linarith)
        (by simpa [shortSevenMiddle, NQ.val_ofFrac] using hbench)
        (by linarith : 0 ≤ s - 4 * a) (by norm_num [shortSevenMiddle, NQ.val_ofFrac]; linarith)
        (by linarith) (fun _ _ _ he => by simp [shortSevenMiddle] at he)
      norm_num [shortSevenMiddle] at h
      linarith
    exact right_five_windows (lo := NQ.ofFrac 43 1050) (hi := NQ.ofFrac 21 500)
      (rate := NQ.ofFrac 23 20) g27ShortMiddle_strict D hs
      (by norm_num [NQ.val_ofFrac]) (by simpa [NQ.val_ofFrac] using ha)
      (by simpa [NQ.val_ofFrac] using ha') (by linarith) (by norm_num [NQ.val_ofFrac]; exact h7)
  have h7 : windowMass P a (s - 4 * a) ≤ 37 / 250 * a := by
    have h := T5b.sevenfoldGateRemoved shortSevenLate_ok D.hP D.hS
      (by norm_num [shortSevenLate, NQ.val_ofFrac]; linarith)
      (by norm_num [shortSevenLate, NQ.val_ofFrac]; linarith)
      (by simpa [shortSevenLate, NQ.val_ofFrac] using hbench)
      (by linarith : 0 ≤ s - 4 * a) (by norm_num [shortSevenLate, NQ.val_ofFrac]; linarith)
      (by linarith) (fun _ _ _ he => by simp [shortSevenLate] at he)
    norm_num [shortSevenLate] at h
    linarith
  rcases le_total a (43 / 1000) with ha'' | ha''
  · exact right_five_windows (lo := NQ.ofFrac 21 500) (hi := NQ.ofFrac 43 1000)
      (rate := NQ.ofFrac 287 250) g27ShortLate_strict D hs
      (by norm_num [NQ.val_ofFrac]) (by simpa [NQ.val_ofFrac] using ha')
      (by simpa [NQ.val_ofFrac] using ha'') ha'' (by norm_num [NQ.val_ofFrac]; exact h7)
  exact right_five_trim D hs ha'' ha₁ h7

private theorem six_shell_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 1 / 23 ≤ a) (ha₁ : a ≤ 107 / 2000)
    (hbudget : 6 * (s - 3 * a) ≤ 1 + a) :
    (41 / 44) * a + P (s - 4 * a) < Row26.bound s := by
  rcases lt_or_ge (6 * a) s with hstep | hstep
  · have h := T5b.levScoreStrict g27SixUnit_strict.1 g27SixUnit_strict.2
      (by norm_num [g27SixUnit, NQ.val_ofFrac]) rfl hP hD
      (by simpa [g27SixUnit, NQ.val_ofFrac] using hs₀)
      (by simpa [g27SixUnit, NQ.val_ofFrac] using hs₁)
      (by simpa [g27SixUnit, NQ.val_ofFrac] using ha₀)
      (by simpa [g27SixUnit, NQ.val_ofFrac] using ha₁)
      (fun r hr _ _ => by
        simp only [g27SixUnit, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] <;> linarith)
      (by norm_num [g27SixUnit, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]; linarith)
      (by
        intro _
        norm_num [g27SixUnit, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
        linarith)
    have ht : g27SixUnit.top s a = s - 4 * a := by
      norm_num [g27SixUnit, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      ring
    rw [ht] at h
    norm_num [g27SixUnit, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
    unfold Row26.bound
    linarith only [h]
  · have h := T5b.levScoreStrict g27SixStepped_strict.1 g27SixStepped_strict.2
      (by norm_num [g27SixStepped, NQ.val_ofFrac]) rfl hP hD
      (by simpa [g27SixStepped, NQ.val_ofFrac] using hs₀)
      (by simpa [g27SixStepped, NQ.val_ofFrac] using hs₁)
      (by simpa [g27SixStepped, NQ.val_ofFrac] using ha₀)
      (by simpa [g27SixStepped, NQ.val_ofFrac] using ha₁)
      (fun r hr _ _ => by
        simp only [g27SixStepped, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] <;> linarith)
      (by norm_num [g27SixStepped, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]; linarith)
      (by simp [g27SixStepped])
    have ht : g27SixStepped.top s a = s - 4 * a := by
      norm_num [g27SixStepped, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      ring
    rw [ht] at h
    norm_num [g27SixStepped, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
    unfold Row26.bound
    linarith only [h]

private theorem seven_shell_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 107 / 2000 ≤ a) (ha₁ : a ≤ 59 / 1050) :
    (91 / 100) * a + P (s - 4 * a) < Row26.bound s := by
  have hstep : s ≤ 6 * a := by linarith
  have h := T5b.levScoreStrict g27SevenStepped_strict.1 g27SevenStepped_strict.2
    (by norm_num [g27SevenStepped, NQ.val_ofFrac]) rfl hP hD
    (by simpa [g27SevenStepped, NQ.val_ofFrac] using hs₀)
    (by simpa [g27SevenStepped, NQ.val_ofFrac] using hs₁)
    (by simpa [g27SevenStepped, NQ.val_ofFrac] using ha₀)
    (by simpa [g27SevenStepped, NQ.val_ofFrac] using ha₁)
    (fun r hr _ _ => by
      simp only [g27SevenStepped, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] <;> linarith)
    (by norm_num [g27SevenStepped, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]; linarith)
    (by simp [g27SevenStepped])
  have ht : g27SevenStepped.top s a = s - 4 * a := by
    norm_num [g27SevenStepped, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
    ring
  rw [ht] at h
  norm_num [g27SevenStepped, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  unfold Row26.bound
  linarith only [h]

/-- Equality is impossible from one twenty-fifth through the end
of the sevenfold shell to the right of seven twenty-thirds. -/
theorem ten_side_mid_right (D : TenSideMidRamp U S P a s) (hs : 7 / 23 < s)
    (ha : a ≤ 59 / 1050) : False := by
  have hs₁ := D.hu.le
  have hbench : 33 / 598 < P (11 / 36) := by
    linarith only [profile_monotone D.hP.toIsProfile hs₁, D.hm, hs]
  rcases le_total a ((4 * s - 1) / 5) with h | h
  · exact right_short D hs h hbench
  have hD := D.hS.mono fun _ hn => hn.1
  have hpair : WindowPairCapUpTo P a s := fun u v h₁ _ h₂ _ => D.hp u v h₁ h₂
  have hthree := three_windows_le (by linarith) (by linarith) (by linarith only [h]) hpair
  rcases le_total a (107 / 2000) with ha₁ | ha₁
  · have h420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
      D.hS.mono fun _ hn => ⟨(by decide : 420 ∣ 4620).trans hn.1, hn.2⟩
    have hmono := profile_monotone D.hP.toIsProfile (show s ≤ 43 / 140 by linarith)
    have hsix : windowMass P a (s - 3 * a) ≤ (2 / 11) * a :=
      T5b.pureSixGate D.hP h420 (by linarith) (by linarith) (by linarith [D.hm])
        (by linarith) (by linarith)
    have hlev := six_shell_lev D.hP hD hs.le hs₁ (by linarith) ha₁ (by linarith)
    unfold Row26.bound at hlev
    rw [windowMass, show s - 3 * a - a = s - 4 * a by ring] at hsix
    linarith only [hthree, hlev, hsix, D.hm]
  · have hseven := T5b.sevenfoldGate shellSeven_ok D.hP D.hS
      (by norm_num [shellSeven, NQ.val_ofFrac]; linarith)
      (by norm_num [shellSeven, NQ.val_ofFrac]; linarith)
      (by simpa [shellSeven, NQ.val_ofFrac] using hbench)
      (by linarith : 0 ≤ s - 3 * a)
      (by norm_num [shellSeven, NQ.val_ofFrac]; linarith) (by linarith)
      (fun _ _ _ he => by simp [shellSeven] at he)
    norm_num [shellSeven] at hseven
    have hlev := seven_shell_lev D.hP hD hs.le hs₁ ha₁ ha
    unfold Row26.bound at hlev
    rw [windowMass, show s - 3 * a - a = s - 4 * a by ring] at hseven
    linarith only [hthree, hlev, hseven, D.hm]

end Erdos361.Reciprocal
