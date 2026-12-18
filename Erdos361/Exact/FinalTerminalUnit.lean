module

public import Erdos361.Exact.FinalTerminalHeavy
public import Erdos361.Exact.FinalTerminalStrips
import Erdos361.UpperBound.Anchors.A5.Basic
import Erdos361.UpperBound.Anchors.A5.Terminal
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# Strictness for the unit donor

A reflected donor accounts for the vacancies below the shell top.
The two window bounds force a full first interval in the equality case.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared A5

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A shell with a heavy donor or a full lower quarter cannot attain equality. -/
theorem final_terminal_unit (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 17 / 133 ≤ a) (ha₂ : a < 1 / 7) (hm : 3 / 28 ≤ P (37 / 84))
    (hp : (1 - 7 * a) / 12 < P (a + (1 - 7 * a) / 3) ∨
      P (a + (1 - 7 * a) / 12) = (1 - 7 * a) / 12 ∧
      P (a + (1 - 7 * a) / 3) = (1 - 7 * a) / 12) : False := by
  classical
  have hl := hP.le_atTop
  have ha : 0 < a := by linarith
  have hL := entry hP h420 (by linarith) (by linarith)
  rw [show (1 - 4 * a) / 3 = a + (1 - 7 * a) / 3 by ring] at hL
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale z hz
  set s := min (37 / 84) ((1 - a) / 2 + (1 - 7 * a) / 6) with hs
  have hs₁ : s ≤ 37 / 84 := min_le_left _ _
  have hs₂ : s ≤ (1 - a) / 2 + (1 - 7 * a) / 6 := min_le_right _ _
  have hs₃ : (1 - a) / 2 + (1 - 7 * a) / 24 ≤ s := le_min (by linarith) (by linarith)
  have hs₄ := profile_sub_le hP.toIsProfile hs₁
  obtain ⟨y, b, hbt, hPb, hlo, hhi, hbLim, hyS, hgcd, hblock⟩ :=
    final_terminal_heavy hP h420 (s := s) (by linarith) ha₂ (by linarith) (by linarith)
      (by linarith) hp
  have hple : (1 - 7 * a) / 12 ≤ P (a + (1 - 7 * a) / 3) := by
    rcases hp with h | ⟨_, h⟩ <;> linarith
  set W := (1 - 7 * a) / 3 with hW
  set p := P (a + W) with hpdef
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod 1) = 0 :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  have hfill1 {A Z : ℕ → ℝ} (hf : ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 1) = 0 → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n :=
    hf.mono fun n hn z _ => hn z
  -- The sevenfold block: `5w + 2p ≤ 3W`.
  have h7 : 7 * a + 5 * (b - a) + 2 * p ≤ 1 := by
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
    rcases one_le_or_le_one_of_block hP hres hA hZ (hfill1 hfill) with h | h <;>
      push_cast at h <;> linarith
  have ha' : a < 19 / 140 := by
    by_contra! h
    have hr := reflectedShell_minimum hP ha 1 (t := (1 + 2 * a) / 3) (s := 37 / 84)
      (by linarith) (by linarith)
    push_cast at hr
    rw [max_eq_right (by linarith)] at hr
    linarith
  -- The fourfold block bounds the top member of the prefix through the cutoff.
  obtain ⟨A₄, Z₄, hA₄, hZ₄, hfill₄⟩ := hblock 4 (by norm_num)
  obtain ⟨M, m, -, hms, hPm, hMlim, -, hMmem⟩ :=
    exists_prefixTop hP (s := 37 / 84) (by norm_num) (by linarith)
  have hMS : ∀ᶠ n in U, M n ∈ S n := hMmem.mono fun n hn => (mem_prefixMembers.mp hn.2.1).2
  obtain ⟨hMn, hNlim⟩ := tendsto_target_sub hl hMlim (by linarith)
  have hNS : ∀ᶠ n in U, n - M n ∉ S n := by
    filter_upwards [hMS, hMn, hP.omits] with n hM hMn ho hN
    apply ho
    have h := (S n).add_mem hN hM
    rwa [Nat.sub_add_cancel hMn] at h
  have hmK : m ≤ 1 - 4 * a - 2 * (b - a) - 2 * p := by
    by_contra! hgt
    have hmem := mem_of_block hl hA₄ hZ₄ hNlim (by push_cast; linarith) (by push_cast; linarith)
      (hfill1 hfill₄) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    obtain ⟨n, hn, hn'⟩ := (hmem.and hNS).exists
    exact hn' hn
  -- The translated fivefold block empties `(a + W, a + 3W/2 - w + p)`.
  obtain ⟨A₅, Z₅, hA₅, hZ₅, hfill₅⟩ := hblock 5 (by norm_num)
  have hflat := (exclusion U S P (a + W) (a + 3 * W / 2 - (b - a) + p) hP.toIsProfile hP.omits
    fun z ζ hlo hhi hzS hzlim => by
      have h2z : Tendsto (fun n => ((2 * z n : ℕ) : ℝ) / n) U (𝓝 (2 * ζ)) :=
        (hzlim.const_mul 2).congr fun n => by push_cast; ring
      obtain ⟨hzn, h2lim⟩ := tendsto_target_sub hl h2z (by linarith)
      have hmem := mem_of_block hl hA₅ hZ₅ h2lim (by push_cast; linarith)
        (by push_cast; linarith) (hfill1 hfill₅)
        (Eventually.of_forall fun _ => Subsingleton.elim _ _)
      filter_upwards [hmem, hzn, hzS] with n hn hzn' hz
      have h := (S n).add_mem hn ((S n).add_mem hz hz)
      rwa [← two_mul, Nat.sub_add_cancel hzn'] at h).2
  set u := 1 - 37 / 84 - a with hu
  have hp' := profile_le_of_flat hP.toIsProfile (c := u - 2 * a) (by linarith) hflat
    (by linarith)
  have hX : max 0 (u - 2 * a - (a + 3 * W / 2 - (b - a) + p)) ≤ 3 * W / 7 - p :=
    max_le (by linarith) (by linarith)
  -- Two saturated triples at the period `x_n` bound `P(u)`.
  have hw₁ := windowSum_le hP h420 ha (c := a + W) (by linarith) (by linarith) hgcd
    (t₀ := u) (t₁ := u) (t₂ := u - 2 * a) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hw₂ := windowSum_le hP h420 ha (c := a + W) (by linarith) (by linarith) hgcd
    (t₀ := u) (t₁ := u - a) (t₂ := u - a) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  simp only [windowMass] at hw₁ hw₂
  rw [hzero (u - 2 * a - a) (by linarith)] at hw₁
  rw [show u - a - a = u - 2 * a by ring] at hw₂
  -- Any shell mass past u leaves too many vacancies by reflection.
  have hmu : m ≤ u := by
    by_contra! hmu
    by_cases hcase : (1 + 2 * a) / 3 ≤ 1 - m - b
    · have hpair := pairCount_of_omitted hP.toIsProfile hl hNlim hNS ha.le
        (show a ≤ b by linarith) (by linarith)
      rw [hPb, hzero a le_rfl] at hpair
      have h₂ := profile_sub_le hP.toIsProfile hcase
      rcases le_or_gt m (1 - m - a) with h | h
      · have := profile_monotone hP.toIsProfile h
        linarith
      have h₁ := profile_sub_le hP.toIsProfile h.le
      have he : m = 37 / 84 := by linarith
      have hr := reflectedShell_minimum hP ha 1 (t := 1 - m - a) (s := 37 / 84)
        (by linarith) (by linarith)
      push_cast at hr
      rw [max_eq_left (by linarith)] at hr
      linarith
    · replace hcase := not_le.mp hcase
      have hT : Tendsto (fun n : ℕ => (⌊(1 + 2 * a) / 3 * n⌋₊ : ℝ) / n) U
          (𝓝 ((1 + 2 * a) / 3)) :=
        tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by linarith)))
      have hgap := (shellGap U S P a _ _ _ _ hP hT hMlim (by linarith)).2 y b hyS hbLim
      exact hgap ⟨by linarith, by linarith⟩
  -- Equality in both window bounds forces the donor to fill the first interval.
  have hPu := profile_monotone hP.toIsProfile hmu
  have hpfull : p = 3 * W / 7 := by
    rcases le_total 0 (u - 2 * a - (a + 3 * W / 2 - (b - a) + p)) with h | h
    · rw [max_eq_right h] at hp'
      linarith
    · rw [max_eq_left h] at hp'
      linarith
  have hb : b = 1 / 7 := by linarith
  rw [hb] at hPb
  have hthrough := profile_monotone hP.toIsProfile (show m ≤ 3 / 7 by linarith)
  have hsite := profile_sub_le hP.toIsProfile (show (1 + 2 * a) / 3 ≤ 3 / 7 by linarith)
  have hstrip := final_terminal_strips hP (by linarith) (by linarith) (by linarith)
  linarith

end Erdos361.Reciprocal
