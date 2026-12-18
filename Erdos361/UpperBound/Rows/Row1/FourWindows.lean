module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A1.Sixfold
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.RampPair
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The four-window range at `79/280` -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row1

open Shared

private theorem sixfold_order_nine_rank {b : ZMod 9} {B : Finset (ZMod 9)}
    (hB₀ : 0 ∈ B) (hb : 3 * b = 0) (hmiss : b ∉ 6 • B) : B.card ≤ 1 := by
  by_contra! h
  have hother : ∃ r ∈ B, r ≠ 0 := by
    by_contra! hex
    have hsub : B ⊆ {0} := fun r hr => Finset.mem_singleton.mpr (hex r hr)
    have hcard : B.card ≤ 1 := by simpa using Finset.card_le_card hsub
    exact (not_le.mpr h) hcard
  obtain ⟨r, hr, hr₀⟩ := hother
  have hsub : ({0, r} : Finset (ZMod 9)) ⊆ B := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hB₀
    · exact hr
  exact hmiss ((Finset.nsmul_subset_nsmul_left hsub) (A1.nine r b hr₀ hb))

private theorem short_power_rank {U : Ultrafilter ℕ} {e h : ℕ} {B : Finset (ZMod e)} {b : ZMod e}
    (hh : h = 6 ∨ h = 10) (he : 0 < e) (hnd : ¬ e ∣ 420) (hB₀ : 0 ∈ B)
    (hmiss : b ∉ h • B) (hcard : h * B.card + 3 ≤ e + h)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) :
    (B.card : ℝ) ≤ (if h = 6 then 3 / 16 else 2 / 13) * e := by
  rcases hh with rfl | rfl
  · have hrank : 16 * B.card ≤ 3 * e := by
      by_cases he₂₄ : 24 ≤ e
      · omega
      by_cases he₉ : e = 9
      · subst e
        obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
        have hb₃ : 3 * b = 0 := by
          change ((3 : ℕ) : ZMod 9) * b = 0
          rw [← hbn, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
          obtain ⟨q, hq⟩ := (by decide : 3 ∣ 420).trans hn
          exact ⟨q, by rw [hq]; ring⟩
        have h := sixfold_order_nine_rank hB₀ hb₃ hmiss
        omega
      have he₂₃ : e ≤ 23 := by omega
      interval_cases e <;> first | exact (hnd (by decide)).elim | omega
    have hrank' : (16 : ℝ) * B.card ≤ 3 * e := by exact_mod_cast hrank
    norm_num at hrank' ⊢
    linarith only [hrank']
  · have hrank : 13 * B.card ≤ 2 * e := by
      by_cases he₁₅ : 15 ≤ e
      · omega
      have he₁₄ : e ≤ 14 := by omega
      interval_cases e <;> first | exact (hnd (by decide)).elim | omega
    have hrank' : (13 : ℝ) * B.card ≤ 2 * e := by exact_mod_cast hrank
    norm_num at hrank' ⊢
    linarith only [hrank']

private theorem short_power_comparison {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} {h : ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (hat : a ≤ t) (hh : h = 6 ∨ h = 10) (hbud : (h : ℝ) * t ≤ 1 + a) :
    windowMass P a t ≤ a / h ∨ P t ≤ (if h = 6 then 3 / 16 else 2 / 13) * (t - a) := by
  rcases le_or_gt (windowMass P a t) (a / h) with hbound | hex
  · exact Or.inl hbound
  right
  have hh₀ : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  have hhev : Even h := by rcases hh with rfl | rfl <;> decide
  let x := fun n => leastPositive (S n)
  have hy : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  obtain ⟨e, T, b, _, B, he, hnd, _, _, hodd, heven, hB₀, _, hmiss, _, hT, _, hfix⟩ :=
    Row3.exists_powerIndexOn (h := h) (t := t) (β := 1 / (h : ℝ)) hP hy h420 (by decide) (by omega)
      (by rw [one_div, mul_inv_cancel₀ hh₀]) (ha.le.trans hat) hbud
      (by simpa only [one_div_mul_eq_div] using hex)
  let _ : NeZero e := ⟨he.ne'⟩
  have hcard : h * B.card + 3 ≤ e + h := by
    rcases Nat.mod_two_eq_zero_or_one e with hp | hp
    · have := heven hhev hp
      omega
    · exact hodd hhev hp
  have hB := short_power_rank hh he hnd hB₀ hmiss hcard h420 (hfix.mono fun _ hn => hn.1)
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B := by
    filter_upwards [hfix] with n hn z hz hzT
    rw [← hn.2.2.2.2.1]
    exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hz hzT,
      ZMod.cast_natCast hn.2.2.2.1 z⟩
  have hmass := Row3.window_layer hP hT hlab ha.le hat le_rfl
  rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl, sub_zero] at hmass
  have hwidth := mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hat)
  apply le_of_mul_le_mul_right _ (by exact_mod_cast he : (0 : ℝ) < e)
  nlinarith only [hmass, hwidth]

/-- The first pair and the sixfold and tenfold comparisons cover the four-window range. -/
theorem scaled_four_windows : ScaledPrefixBound 420 (79 / 280) (1 / 20) (59 / 1000) (9 / 140) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hex => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hpair := ramp_pair_le_half hP h420 haLo (by linarith only [haHi]) hex
  unfold windowMass at hpair
  rw [show (79 / 280 : ℝ) - a - a = 79 / 280 - 2 * a by ring] at hpair
  have ha : 0 < a := by linarith only [haLo]
  have h₆ := short_power_comparison (h := 6) (t := 79 / 280 - 2 * a) hP h420 ha
    (by linarith only [haHi]) (Or.inl rfl) (by norm_num; linarith only [haLo])
  norm_num at h₆
  rcases h₆ with h₆ | h₆
  swap
  · linarith only [hpair, h₆, hex, haLo, haHi]
  unfold windowMass at h₆
  rw [show (79 / 280 : ℝ) - 2 * a - a = 79 / 280 - 3 * a by ring] at h₆
  have h₁₀ := short_power_comparison (h := 10) (t := 79 / 280 - 3 * a) hP h420 ha
    (by linarith only [haHi]) (Or.inr rfl) (by norm_num; linarith only [haLo])
  norm_num at h₁₀
  rcases h₁₀ with h₁₀ | h₁₀
  · unfold windowMass at h₁₀
    have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (79 / 280 - 3 * a - a)
      (by linarith only [haLo])
    rw [hzero, sub_zero] at h₁₀
    linarith only [hpair, h₆, h₁₀, hex, haHi]
  · linarith only [hpair, h₆, h₁₀, hex, haLo, haHi]

end Erdos361.Row1
