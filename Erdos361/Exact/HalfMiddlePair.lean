module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row14.Main
import Erdos361.UpperBound.Rows.Row16.VerySmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A full tail excludes excess in paired windows of any period

The upper bound at 11/24 forces a full tail on multiples of thirty.
A saturated pair would supply all sufficiently large multiples of a
fixed order. A term of the tail in the target class completes the sum.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

private theorem half_middle_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c Y : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h30 : ∀ᶠ n in U, 30 ∣ n) (hc : 11 / 24 < c) (hch : c ≤ 1 / 2)
    (hm : c - 1 / 3 ≤ P c) (hy : IsActualPeriod U S y Y) : WindowPairCap P Y := by
  have hrow := row14_holds (11 / 24) (by norm_num) (by norm_num)
  have hb := Shared.profileLeOfThreshold (U : Filter ℕ) S P 30 (11 / 24) _
    hP.toIsProfile (by norm_num) (h30.and hP.omits) hrow
  norm_num at hb
  have heven := h30.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 30).trans hn)
  have hpair (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    by_contra! h
    obtain ⟨d, b, A, B, T, V, θ, _, hd, _, _, _, hzero, hsub, _, _, _, _, _, hθ, hsat⟩ :=
      saturatedWindowPair_profile hP heven hy hu huv hbud
        (show windowMass P Y u + windowMass P Y v =
          Y / 2 + (windowMass P Y u + windowMass P Y v - Y / 2) by linarith) (sub_pos.mpr h)
    have hAB : (0 : ZMod d) ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hzero (hsub hzero)
    have : NeZero d := ⟨hd.ne'⟩
    have hcut (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
      Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le ht))
    obtain ⟨z, ζ, hz, hlim, _, hζ⟩ := exists_shell_residue hP
      (hcut (11 / 24) (by norm_num)) (hcut c (by linarith)) hc (fun n => (n : ZMod d))
      (by linarith [div_pos (sub_pos.mpr hc) (show (0 : ℝ) < d by exact_mod_cast hd)])
    have hsmall := hθ.eventually (gt_mem_nhds (show 0 < Y / 2 by linarith [hy.pos]))
    have hz' := hlim.eventually (gt_mem_nhds
      (show ζ < 1 / 2 + min (Y / 2) (1 / 4) by
        rcases min_choice (Y / 2) (1 / 4) with h | h <;> rw [h] <;> linarith [hy.pos]))
    have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
    obtain ⟨n, hn, hno, ht, ⟨_, _, hfill⟩, ⟨hzS, hzm⟩, hzn⟩ :=
      (hpos.and
        (hP.omits.and (hsmall.and (hsat.and (hz.and hz'))))).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have htop := (div_lt_iff₀ hn').mp hzn
    have hzn' : z n ≤ n := by
      exact_mod_cast (show (z n : ℝ) ≤ n by
        linarith [mul_le_mul_of_nonneg_right (min_le_right (Y / 2) (1 / 4)) hn'.le])
    have hrest : n - z n ∈ S n := by
      apply hfill
      · rwa [Nat.cast_sub hzn', hzm, sub_self]
      · rw [Nat.cast_sub hzn']
        linarith [(div_lt_iff₀ hn').mp ht, mul_le_mul_of_nonneg_right hbud hn'.le,
          mul_le_mul_of_nonneg_right (min_le_left (Y / 2) (1 / 4)) hn'.le]
    exact hno (by simpa only [Nat.add_sub_of_le hzn'] using (S n).add_mem hzS hrest)
  intro u v hu hv hbud
  rcases le_total u v with h | h
  · exact hpair u v hu h hbud
  · rw [add_comm]
    exact hpair v u hv h (by linarith)

/-- At scale zero, rounding to a positive period and reversing 90
windows gives a bound of 9/80 through 9/20. -/
theorem half_middle_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 11 / 24 < c) (hch : c ≤ 1 / 2) (hm : c - 1 / 3 ≤ P c) (ha : 0 ≤ a) :
    0 < a ∧ WindowPairCap P a := by
  have hcap := fun {Y : ℝ} {y : ℕ → ℕ} (hy : IsActualPeriod U S y Y) =>
    half_middle_cap hP (hS.mono fun _ h => h.1) hc hch hm hy
  rcases ha.eq_or_lt with h | h
  · subst a
    obtain ⟨y, hy⟩ := Row16.exists_rounded_period hP (hS.mono fun _ h => h.2)
    have hrev := reverseWindows hP.toIsProfile hy.pos.le (hcap hy) (9 / 20) 90
      (by norm_num) (by norm_num)
    norm_num [sum_windowMass_range] at hrev
    rw [Shared.profile_of_nonpos hP.toIsProfile (le_refl 0)] at hrev
    linarith [Shared.profile_sub_le hP.toIsProfile (show 9 / 20 ≤ c by linarith)]
  · exact ⟨h, hcap (leastPositive_actualPeriod hP h)⟩

end Erdos361.Reciprocal
