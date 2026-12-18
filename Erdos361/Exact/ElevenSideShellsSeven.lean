module

import Erdos361.Exact.ElevenSideLevStrict
public import Erdos361.UpperBound.Rows.Row21.Basic
import Erdos361.Certificates.LevBranches.R84High
import Erdos361.Certificates.LevBranches.R84Low
import Erdos361.Certificates.T5bSevenfold.Slabs420
import Erdos361.UpperBound.Rows.T5b.Lev
import Erdos361.UpperBound.Rows.T5b.Removed
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The sevenfold comparison at equality on Row 21

At a slab boundary use the slab on the left. Its benchmark
is then strictly below the mass at the actual cutoff.
-/

@[expose] public section

open Filter
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared Row21 Certificates Certificates.T5bSevenfold

private theorem exists_strict_slab {s : ℝ} (hl : 3 / 10 < s) (hr : s ≤ 7 / 23) :
    ∃ j : ℕ, j < 32 ∧ (2208 + j : ℝ) / 7360 < s ∧ s ≤ (2209 + j : ℝ) / 7360 := by
  have hx : 0 < 7360 * s - 2208 := by linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hx).ne'
  have hlow := Nat.le_ceil (7360 * s - 2208)
  have hhigh := Nat.ceil_lt_add_one hx.le
  rw [hj, Nat.cast_succ] at hlow hhigh
  refine ⟨j, ?_, by linarith, by linarith⟩
  exact_mod_cast (show (j : ℝ) < (32 : ℝ) by linarith)

private theorem eleven_of_slabs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {G : Spec} {slabs : List (List (ℕ × ℕ × List ℕ × List A15Powers.Choice))} {H : ℝ}
    (hG : G.r84SlabsOK slabs = true) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, G.modulus ∣ n) (hlow : (G.low.val : ℝ) ≤ a)
    (hH : 4 * (G.low.val : ℝ) + H ≤ 3 / 10) (hH₀ : 0 ≤ H) {s : ℝ} (hl : 3 / 10 < s)
    (hr : s ≤ 7 / 23) (hex : P s = bound s) {b : ZMod 11} {Q : Finset (ZMod 11)}
    (hj : Q.card = 2) (hQ₀ : 0 ∈ Q) (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (htails : ∀ c : NQ, s - 4 * a ≤ c.val → H ≤ c.val →
      T5b.SevenTails U S { G with cap := c } 11 Q) :
    False := by
  obtain ⟨j, hj32, hlo, hhi⟩ := exists_strict_slab hl hr
  have hok : (G.r84Slab j).exactOK (slabs.getD j []) 11 Q.card = true := by
    rw [hj]
    exact List.all_eq_true.mp hG j (List.mem_range.mpr hj32)
  have hcut : ((G.r84Slab j).cutoff.val : ℝ) = (2209 + j : ℝ) / 7360 := by
    simp [Spec.r84Slab, NQ.val_ofFrac]
  have hbench : ((G.r84Slab j).bench.val : ℝ) = (1104 + j : ℝ) / 20240 := by
    simp [Spec.r84Slab, NQ.val_ofFrac]
  have hcap : ((G.r84Slab j).cap.val : ℝ) = max ((2209 + j : ℝ) / 7360 - 4 * G.low.val) 0 := by
    simp [Spec.r84Slab, NQ.val_tsub, NQ.val_nsmul, NQ.val_ofFrac]
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hmax := le_max_left ((2209 + j : ℝ) / 7360 - 4 * G.low.val) 0
  have hc₁ : s - 4 * a ≤ ((G.r84Slab j).cap.val : ℝ) := by rw [hcap]; linarith
  have hc₂ : H ≤ ((G.r84Slab j).cap.val : ℝ) := by rw [hcap]; linarith
  have hcutoff : ((G.r84Slab j).low.val : ℝ) ≤ (G.r84Slab j).cutoff.val := by
    change (G.low.val : ℝ) ≤ _
    rw [hcut]
    linarith
  have hle := T5b.exact_profile_le (G := G.r84Slab j) hP (by norm_num) hQ₀ hmiss hb hclass hok
    (fun _ => htails _ hc₁ hc₂) hlow hcutoff
  rw [hcut, hbench] at hle
  have hmono := profile_monotone hP.toIsProfile hhi
  unfold bound at hex
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sevenLow_checks : LevBranches.r84Low.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, LevBranches.r84Low.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sevenHigh_checks : LevBranches.r84High.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, LevBranches.r84High.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The two doubled pairs and sevenfold comparison leave a shorter
prefix whose translated Lev score is strictly too small. -/
theorem eleven_side_sevenfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 3 / 10 < s) (hr : s ≤ 7 / 23) (hex : P s = bound s)
    (ha₀ : 39 / 1000 ≤ a) (ha₁ : a ≤ 33 / 800) (hpair : WindowPairCapUpTo P a (7 / 23)) :
    False := by
  have hd03 := hpair s (s - 3 * a) (by linarith) hr (by linarith) (by linarith) (by linarith)
  have hd12 := hpair (s - a) (s - 2 * a) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have h7 : 3 / 55 < P (7 / 23) := by
    have := profile_monotone hP.toIsProfile hr
    unfold bound at hex
    linarith
  have hD : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => hn.1
  -- The sevenfold gate and the Lev score at the rate of each range.
  obtain ⟨β, h4, hlev⟩ : ∃ β : ℝ, windowMass P a (s - 4 * a) ≤ β * a ∧
      (1 + β) * a + P (s - 5 * a) < bound s := by
    rcases le_total a (1 / 25) with ha | ha
    · refine ⟨4 / 25, T5b.sevenfoldLow420 (t := s - 4 * a) hP hclass ha₀ ha h7 (by linarith)
        (by linarith) (by linarith) fun b Q hj hQ₀ hmiss _ hb htails => ?_, ?_⟩
      · refine eleven_of_slabs low420_slabs hP hD ?_ ?_ (by norm_num) hl hr hex hj hQ₀ hmiss hb
          htails
        all_goals norm_num [low420, NQ.val_ofFrac]
        linarith
      · have h := T5b.levScoreStrict (s := s) sevenLow_checks.1 sevenLow_checks.2
          (by norm_num [LevBranches.r84Low, NQ.val_ofFrac]) rfl hP hD
          (by norm_num [LevBranches.r84Low, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84Low, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84Low, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84Low, NQ.val_ofFrac]; linarith) (by simp [LevBranches.r84Low])
          (by norm_num [LevBranches.r84Low, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate,
            SQ.val_ofNQ]; linarith)
          (fun _ => by norm_num [LevBranches.r84Low, LevBranches.Box.top, NQ.val_ofFrac,
            SQ.val_negate, SQ.val_ofNQ]; linarith)
        have htop : LevBranches.r84Low.top s a = s - 5 * a := by
          norm_num [LevBranches.r84Low, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate,
            SQ.val_ofNQ]
          ring
        rw [htop] at h
        norm_num [LevBranches.r84Low, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
        unfold bound
        linarith
    · refine ⟨37 / 250, T5b.sevenfoldHigh420 (t := s - 4 * a) hP hclass ha ha₁ h7 (by linarith)
        (by linarith) (by linarith) fun b Q hj hQ₀ hmiss _ hb htails => ?_, ?_⟩
      · refine eleven_of_slabs high420_slabs hP hD ?_ ?_ (by norm_num) hl hr hex hj hQ₀ hmiss hb
          htails
        all_goals norm_num [high420, NQ.val_ofFrac]
        linarith
      · have h := T5b.levScoreStrict (s := s) sevenHigh_checks.1 sevenHigh_checks.2
          (by norm_num [LevBranches.r84High, NQ.val_ofFrac]) rfl hP hD
          (by norm_num [LevBranches.r84High, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84High, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84High, NQ.val_ofFrac]; linarith)
          (by norm_num [LevBranches.r84High, NQ.val_ofFrac]; linarith)
          (by simp [LevBranches.r84High])
          (by norm_num [LevBranches.r84High, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate,
            SQ.val_ofNQ]; linarith)
          (fun _ => by norm_num [LevBranches.r84High, LevBranches.Box.top, NQ.val_ofFrac,
            SQ.val_negate, SQ.val_ofNQ]; linarith)
        have htop : LevBranches.r84High.top s a = s - 5 * a := by
          norm_num [LevBranches.r84High, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate,
            SQ.val_ofNQ]
          ring
        rw [htop] at h
        norm_num [LevBranches.r84High, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
        unfold bound
        linarith
  -- Telescope the five windows.
  have k1 : P (s - a - a) = P (s - 2 * a) := by congr 1; ring
  have k2 : P (s - 2 * a - a) = P (s - 3 * a) := by congr 1; ring
  have k3 : P (s - 3 * a - a) = P (s - 4 * a) := by congr 1; ring
  have k4 : P (s - 4 * a - a) = P (s - 5 * a) := by congr 1; ring
  simp only [windowMass] at hd03 hd12 h4
  linarith

end Erdos361.Reciprocal
