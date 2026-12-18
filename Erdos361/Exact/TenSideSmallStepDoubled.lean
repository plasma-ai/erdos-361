module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Exact.TenSideSmallStepRanks
import Erdos361.Exact.TenSideSmallStepSupport
import Erdos361.UpperBound.Anchors.A15.DoubledProfile
import Erdos361.UpperBound.Rows.Row3.StepCensus
import Erdos361.UpperBound.Rows.Row3.StepLarge
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The doubled pair at equality for multiples of 60060 -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared T6 A15

/-- Trim each cutoff by less than half the excess. This gives a strict
budget while keeping the violation. -/
private theorem step_trim_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y u v : ℝ} (hP : StandingProfile U S P a) (hY : 0 < Y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hbudget : 2 * (u + v) ≤ 1 + Y)
    (hviol : Y / 2 < windowMass P Y u + windowMass P Y v) :
    ∃ t w : ℝ, 0 ≤ t ∧ 0 ≤ w ∧ 2 * (t + w) < 1 + Y ∧
      Y / 2 < windowMass P Y t + windowMass P Y w := by
  obtain ⟨ε, hε, hgap⟩ := exists_between
    (show 0 < (windowMass P Y u + windowMass P Y v - Y / 2) / 2 by linarith only [hviol])
  have htrim (t : ℝ) (ht : 0 ≤ t) :
      windowMass P Y t ≤ windowMass P Y (max 0 (t - ε)) + ε := by
    have hle := max_le ht (sub_le_self t hε.le)
    unfold windowMass
    linarith only [profile_sub_le hP.toIsProfile hle, le_max_right 0 (t - ε),
      profile_monotone hP.toIsProfile (sub_le_sub hle (le_refl Y))]
  refine ⟨max 0 (u - ε), max 0 (v - ε), le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · rcases max_choice 0 (u - ε) with h | h <;>
      rcases max_choice 0 (v - ε) with h' | h' <;>
      linarith only [h, h', hbudget, hu, hv, hY, hε]
  · linarith only [hgap, htrim u hu, htrim v hv]

/-- For any actual period of scale at least 11/500, a violation gives
tails strictly below 239/500. The exceptional supports and the rank
comparison both give a strict deficit at 67/220. -/
theorem step_doubled_pair_of_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y u v : ℝ} (hP : StandingProfile U S P a) (ha : 11 / 500 ≤ a)
    (hy : IsActualPeriod U S y Y) (hY : 11 / 500 ≤ Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hexcess : 3 / 55 ≤ P (67 / 220)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbudget : 2 * (u + v) ≤ 1 + Y) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  by_contra! hviol
  obtain ⟨t, w, ht, hw, hstrict, hpair⟩ := step_trim_pair hP hy.pos hu hv hbudget hviol
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n :=
    h60060.mono fun _ hn => (by decide : 420 ∣ 60060).trans hn
  obtain ⟨d, L, b, θ, hd, -, hL₀, hL, hmiss, hc, hθ, hraw⟩ :=
    exists_contracted_doubled_tails_of_excess hP hy h420 ht hw hstrict.le hpair
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b := hraw.mono fun _ hn => hn.2.1
  have hdq : ¬ d ∣ 60060 := by
    intro hdq
    obtain ⟨n, hn, hbn⟩ := (h60060.and hb).exists
    have hz : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).mpr (hdq.trans hn)
    exact hmiss (Finset.mem_add.mpr ⟨0, hL₀, 0, hL₀, by rw [add_zero, ← hbn, hz]⟩)
  have htail (H : ℝ) (hstart : t + w - 3 * Y / 2 ≤ H) (r : ZMod d) (hr : r ∈ L) :
      ProfileTail U S (1 : ZMod d) r H := by
    intro ε hε
    filter_upwards [hraw, hθ.eventually (gt_mem_nhds hε),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hθn hn₀
    intro z hz hzH
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have herr := (div_lt_iff₀ hnR).mp hθn
    have hz' : (z : ZMod d) = r := by simpa only [one_mul] using hz
    exact hn.2.2 z (hz'.symm ▸ hr)
      (by linarith only [hzH, herr, mul_le_mul_of_nonneg_right hstart hnR.le])
  have hstart : t + w - 3 * Y / 2 < 239 / 500 := by linarith only [hstrict, hY]
  apply hexcess.not_gt
  by_cases hsupp : d = 9 ∨ d = 17
  · exact profile_lt_of_support_order hsupp hP ha h60060 L b hL₀ hL hmiss hb
      (htail _ hstart.le)
  by_cases ha' : a ≤ (67 / 220 : ℝ)
  swap
  · rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge ha')]
    norm_num
  have hd₀ : 0 < d := by omega
  have : NeZero d := ⟨hd₀.ne'⟩
  have hcap : StepRankCap d := by
    by_cases hlarge : 251 ≤ d
    · exact step_large_cap hlarge
    · push Not at hsupp hlarge
      exact step_census_cap hd hlarge hdq hsupp.1 hsupp.2
  have h1 : IsUnit ((1 : ℕ) : ZMod d) := by simp
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 67 / 220) hd₀ h1
  have hH := max_lt (by norm_num : (0 : ℝ) < 239 / 500) hstart
  exact profile_lt_of_step_rank_cap D hP hcap hE ha ha' (le_max_left _ _)
    (by linarith only [hH]) L b hL₀ hL hc (htail _ (le_max_right _ _)) h60060 hb

end Erdos361.Row3
