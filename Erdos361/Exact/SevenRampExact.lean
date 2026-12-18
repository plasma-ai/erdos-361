module

public import Erdos361.Exact.SevenRampStability
import Erdos361.Exact.FifthsProfile
import Erdos361.Exact.FifthsStability
import Erdos361.Exact.SevenMoreFinite
import Erdos361.Exact.SevenRamp44
import Erdos361.Exact.SevenRamp64
import Erdos361.Exact.SevenRampCentral
import Erdos361.Exact.SevenRampCover
import Erdos361.Exact.SevenRampEstimates
import Erdos361.Exact.SevenRampHigh
import Erdos361.Exact.SevenRampPair
import Erdos361.Exact.SevenRampReverse
import Erdos361.Exact.SevenRampSmall
import Erdos361.Exact.SevenRampTriple
import Erdos361.Exact.SevenRampZero
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-seven counts between two fifths and eleven twenty-fourths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- At positive scale the half-pair cap and the affine cover exclude
every way of attaining the ramp while falling short at the join. -/
private theorem seven_ramp_positive {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : SevenRampData U S P a s) : False := by
  have hc := seven_ramp_pair D
  rcases le_total a (1 / 16) with h | h
  · exact seven_ramp_small D hc h
  rcases seven_ramp_cover D.hl D.hu h with
    ⟨k, hl, hu, hw⟩ | ⟨k, hl, hu, hr⟩ | hm | hd | hb | he | ht | hh | hg | ⟨hs, ha⟩ | ⟨hs, ha⟩
  · exact seven_ramp_width D hc hl hu hw
  · exact seven_ramp_reflection D hc hl hu hr
  · exact seven_ramp_central D hc hm
  · exact seven_ramp_donor D hd
  · exact seven_ramp_double D hb
  · exact seven_ramp_early D he
  · exact seven_ramp_late D ht
  · exact seven_ramp_high D hh
  · exact seven_ramp_triple D hc hg
  · exact seven_ramp_44 D hc hs ha
  · exact seven_ramp_64 D hc hs ha

/-- Equality forces equality at the join. The only compatible profile
there fills the zero class modulo seven. -/
theorem seven_ramp_profile {s : ℝ} (hl : 2 / 5 < s) (hu : s < 11 / 24) :
    SevenRampProfile s := by
  intro U S P a hP hS ha hm
  have he : 1 / 8 ≤ P (11 / 24) := by
    rcases ha.eq_or_lt with rfl | h
    · linarith [seven_ramp_zero hP hS (by linarith : 0 < s) hu (by linarith)]
    have has : a ≤ s := by
      by_contra! hlt
      linarith [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale s hlt.le]
    by_contra! hend
    exact seven_ramp_positive ⟨hP, hS, h, has, hl, hu, hm, hend⟩
  obtain ⟨μ, lam, hL, heq⟩ := seven_ramp_endpoint hP hS ha hl.le hu hm he
  exact (full_zero_label_at hP (hS.mono fun _ h => h.2) ha (by norm_num) hL heq
    (show 0 ≤ s by linarith)).2

theorem seven_ramp_exact {s : ℝ} {M : ℕ → ℕ} (hl : 2 / 5 < s) (hu : s < 11 / 24)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 30 ∣ n → ¬ 7 ∣ n →
      intervalMaximumSize (M n) n = sevenMoreCount (M n) n + 2 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + sevenMoreCount (M n) n + 1 := by
  filter_upwards [seven_ramp_stable hl hu (seven_ramp_profile hl hu) hM,
    eventually_ge_atTop 1000, hM.eventually (lt_mem_nhds (show 7 / 20 < s by linarith)),
    hM.eventually (gt_mem_nhds (show s < 12 / 25 by linarith))] with n hc hn hlo hhi
  intro hd h7
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  have h₁ : 7 * n ≤ 20 * M n := by
    exact_mod_cast (show 7 * (n : ℝ) ≤ 20 * M n by linarith)
  have h₂ : 25 * M n < 12 * n := by
    exact_mod_cast (show 25 * (M n : ℝ) < 12 * n by linarith)
  exact seven_more_finite (by omega) h7 (by omega) h₁ (by omega) (hc hd)

theorem seven_ramp_real {s : ℝ} (hl : 2 / 5 < s) (hu : s < 11 / 24) :
    ∀ᶠ n in atTop, 30 ∣ n → ¬ 7 ∣ n →
      maximumSizeReal s n = sevenMoreCount ⌊s * n⌋₊ n + 2 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + sevenMoreCount N n + 1 := by
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [N, sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
  filter_upwards [seven_ramp_exact hl hu hM, seven_ramp_exact hl hu hN,
    eventually_gt_atTop 0] with n hlow hhigh hn
  intro hd h7
  have hf := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 - s) (Nat.cast_nonneg n))
  have he : ⌊(1 - s) * n⌋₊ < n := by
    exact_mod_cast (show (⌊(1 - s) * n⌋₊ : ℝ) < n by
      linarith [mul_pos (show 0 < s by linarith) (show (0 : ℝ) < n by exact_mod_cast hn)])
  have hh := (hhigh hd h7).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at hh
  exact ⟨(hlow hd h7).1, hh⟩

end Erdos361.Reciprocal
