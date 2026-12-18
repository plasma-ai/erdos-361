module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.Anchors.A5.Small
import Erdos361.UpperBound.Anchors.A5.Terminal
import Erdos361.UpperBound.Anchors.A5.Types
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.Anchors.A6.Large
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# The terminal triangle of the order-eleven ramp

Below four ninths the affine benchmark exceeds the slope-one bound.
The anchor at 10/23 puts the prefix maximum above the cutoff needed
to reflect the donor, even at equality in the affine bound.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The terminal shell excludes the whole triangle below four ninths. -/
theorem final_ramp_terminal_triangle (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 37 / 84 ≤ s) (hs₁ : s < 4 / 9)
    (ha₀ : (13 - 24 * s) / 19 ≤ a) (ha₁ : a ≤ 17 / 133) :
    P s < (5 * s - 1) / 11 := by
  by_contra! hm
  have hentry := A5.entry hP h420 (by linarith) (by linarith)
  rw [show (1 - 4 * a) / 3 = a + (1 - 7 * a) / 3 by ring] at hentry
  have hL : s - (1 + 2 * a) / 3 - P s + P ((1 + 2 * a) / 3) <
      P (a + (1 - 7 * a) / 3) := by linarith
  rcases le_or_gt (P (a + (1 - 7 * a) / 3)) ((1 - 7 * a) / 12) with hp | hp
  · exact A5.lightDonor_of_shell hP (s := s) (by linarith) (by linarith)
      (by linarith) (by linarith) hL hp
  have hl := hP.le_atTop
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  obtain ⟨y, b, hbt, hPb, hlo, -, hbLim, hyS, -, hblock⟩ :=
    A5.heavyDonor_of_shell hP h420 (s := s) (by linarith) (by linarith)
      (by linarith) (by linarith) hL (by linarith) hp
  set W := (1 - 7 * a) / 3 with hW
  set p := P (a + W) with hpdef
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod 1) = 0 :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  have hfill1 {A Z : ℕ → ℝ} (hf : ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 1) = 0 → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n :=
    hf.mono fun n hn z _ => hn z
  -- The sevenfold block bounds the upper displacement by `3W`.
  have h7 : 7 * a + 5 * (b - a) + 2 * p ≤ 1 := by
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
    rcases one_le_or_le_one_of_block hP hres hA hZ (hfill1 hfill) with h | h <;>
      push_cast at h <;> linarith
  -- The reflected fourfold block trims the position of the maximum.
  obtain ⟨A₄, Z₄, hA₄, hZ₄, hfill₄⟩ := hblock 4 (by norm_num)
  obtain ⟨M, m, -, hms, hPm, hMlim, -, hMmem⟩ :=
    exists_prefixTop hP (s := s) (by linarith) (by linarith)
  have hmu : 1 - s - a < m := by
    by_contra! h
    have htop := profile_monotone hP.toIsProfile (show m ≤ 10 / 23 by linarith)
    linarith [A6.profile_le_large hP h420 (by linarith)]
  have hMS : ∀ᶠ n in U, M n ∈ S n := hMmem.mono fun n hn => (mem_prefixMembers.mp hn.2.1).2
  obtain ⟨hMn, hNlim⟩ := A5.tendsto_target_sub hl hMlim (by linarith)
  have hNS : ∀ᶠ n in U, n - M n ∉ S n := by
    filter_upwards [hMS, hMn, hP.omits] with n hM hMn ho hN
    apply ho
    have h := (S n).add_mem hN hM
    rwa [Nat.sub_add_cancel hMn] at h
  have hmK : m ≤ 1 - 4 * a - 2 * (b - a) - 2 * p := by
    by_contra! hgt
    have hmem := A5.mem_of_block hl hA₄ hZ₄ hNlim (by push_cast; linarith) (by push_cast; linarith)
      (hfill1 hfill₄) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    obtain ⟨n, hn, hn'⟩ := (hmem.and hNS).exists
    exact hn' hn
  by_cases hcase : (1 + 2 * a) / 3 ≤ 1 - m - b
  · -- The reflected donor fits inside the shell and charges its entire mass.
    have hpair := A5.pairCount_of_omitted hP.toIsProfile hl hNlim hNS (show 0 ≤ a by linarith)
      (show a ≤ b by linarith) (by linarith)
    rw [hPb, hzero] at hpair
    have h₁ := profile_sub_le hP.toIsProfile (show 1 - m - a ≤ s by linarith)
    have h₂ := profile_sub_le hP.toIsProfile hcase
    linarith
  · -- The doubled shell through the maximum excludes the donor top.
    replace hcase := not_le.mp hcase
    have hT : Tendsto (fun n : ℕ => (⌊(1 + 2 * a) / 3 * n⌋₊ : ℝ) / n) U
        (𝓝 ((1 + 2 * a) / 3)) :=
      tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by linarith)))
    have hgap := (shellGap U S P a _ _ _ _ hP hT hMlim (by linarith)).2 y b hyS hbLim
    exact hgap ⟨by linarith, by linarith⟩

/-- Above the sixfold comparison the terminal triangle covers every
remaining minimum through 17/133. -/
theorem final_ramp_terminal (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 2468 / 5575 < s) (hs₁ : s < 4 / 9)
    (ha₀ : 17 * ((5 * s - 1) / 11) / 15 ≤ a) (ha₁ : a ≤ 17 / 133) :
    P s < (5 * s - 1) / 11 :=
  final_ramp_terminal_triangle hP h420 (by linarith) hs₁ (by linarith) ha₁

end Erdos361.Reciprocal
