module

public import Erdos361.Exact.TenSideHighData
import all Erdos361.Exact.ElevenExtendLargeTrim
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minima at the upper end of the order-ten plateau

The equal pair and two reflections exclude scales below one seventh.
Above it, the fourfold sum of the whole prefix bounds the scale.
A second fourfold sum after trimming can meet the full terminal interval.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

/-- The first fourfold sum bounds the minimum even when the equal
pair cutoff lies above the greatest member of the prefix. -/
private theorem ten_side_high_first (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hs : s = 67 / 220) (hm : P s = 3 / 55) (hb : a < 1 / 4)
    (ht : t = (1 + a) / 4) (hpair : P t ≤ a / 4) : a ≤ 37 / 220 := by
  by_contra! ha
  have hp : 0 < P s := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, hab, hbs, hPb, hpack, _, _, _, hfill⟩ :=
    T3.prefixLevBlock hP (by linarith : 0 ≤ s) hp
  have hright : 1 < 2 * a + 2 * b + 2 * P s := by
    rcases le_total b t with h | h
    · have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ le_rfl
      linarith [Shared.profile_monotone hP.toIsProfile h, Shared.profile_sub_le hP.toIsProfile hab]
    · linarith [Shared.profile_sub_le hP.toIsProfile h]
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h₃ : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 3 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₃ hp.le]
  have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hdiv : d ∣ 4620 ∧ d ∣ 4 := by interval_cases d <;> decide
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = (4 : ℕ) * ρ := by
    filter_upwards [hS] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdiv.1.trans hn.1),
      (ZMod.natCast_eq_zero_iff 4 d).mpr hdiv.2, zero_mul]
  have htypes : d = 1 ∧ j = 1 ∨ d = 1 ∧ j = 2 ∨ d = 2 ∧ j = 1 := by
    interval_cases d <;> interval_cases j <;> omega
  have hlev := hfill 4 (by omega) 1 1
  obtain ⟨n, hn, hr, hmem⟩ := (hP.omits.and (hres.and (hlev (by
    rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num <;> linarith) (by
    rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num <;> linarith)))).exists
  exact hn (hmem n hr (by simp) (by simp))

/-- Two terminal terms exclude a gap above the trimmed prefix. Reflecting
again in twice its greatest member bounds the mass through half the gap. -/
private theorem ten_side_high_trim (hP : StandingProfile U S P a)
    (hs : s = 67 / 220) (ha : 1 / 7 ≤ a) (hb : a ≤ 37 / 220)
    (ht : t = (1 + a) / 4) (htail : P s - P t = s - t)
    (hm : P s = 3 / 55) : (1 - 5 * a) / 8 ≤ P (1 / 2 - s) := by
  let b := 1 - 2 * s - a
  have hts : t < s := by linarith
  have ht₀ : 0 < t := by linarith
  have hb₀ : 0 ≤ b := by unfold b; linarith
  have hx := leastPositive_actualPeriod hP (by linarith : 0 < a)
  have hp : (1 - 5 * a) / 8 ≤ P b := by
    have hgap := eleven_extend_gap hP ht₀.le hts htail hx hb₀
    have hhalf : P s - P (1 - s - a - t) ≤ (s - (1 - s - a - t)) / 2 := by
      apply eleven_extend_half hP (by linarith) (by linarith)
      intro ε hε
      obtain ⟨y, Y, hy, hlo, hhi⟩ := eleven_extend_left hP ht₀ hts htail hε
      exact ⟨_, _, Row1.isActualPeriod_add hx.mem hy.mem hx.tendsto hy.tendsto
        (by linarith), by linarith, by linarith⟩
    unfold b
    linarith [Shared.profile_monotone hP.toIsProfile
      (show 1 - s - a - t ≤ 1 - 2 * t - a by linarith)]
  obtain ⟨z, v, hav, hvb, he, hlim, _, hz⟩ := exists_prefixTop hP hb₀ (by linarith)
  rcases le_or_gt v (1 / 2 - s) with h | h
  · exact hp.trans (he ▸ Shared.profile_monotone hP.toIsProfile h)
  have hv : IsActualPeriod U S z v :=
    ⟨hz.mono fun _ hn => (mem_prefixMembers.mp hn.2.1).2, hlim, by linarith⟩
  have hv' : 1 - 2 * t - v ≤ v := by
    by_contra! hlt
    have hgap := (Shared.shellGap U S P a _ _ _ _ hP
      (tendsto_floor_mul_div hP.le_atTop ht₀.le)
      (tendsto_floor_mul_div hP.le_atTop (ht₀.trans hts).le) hts).2
    have hd := Row1.isActualPeriod_two_mul hv.mem hv.tendsto hv.pos
    exact hgap _ _ hd.mem hd.tendsto ⟨by linarith, by linarith⟩
  unfold b at hvb
  have hgap := eleven_extend_gap hP ht₀.le hts htail hv (by linarith)
  have hhalf : P v - P (1 - 2 * t - v) ≤ (v - (1 - 2 * t - v)) / 2 := by
    apply eleven_extend_half hP (by linarith) hv'
    intro ε hε
    obtain ⟨y, Y, hy, hlo, hhi⟩ := eleven_extend_left hP ht₀ hts htail
      (show 0 < ε / 2 by linarith)
    exact ⟨_, _, Row1.isActualPeriod_two_mul hy.mem hy.tendsto hy.pos, by linarith, by linarith⟩
  have hlow := Shared.profile_sub_le hP.toIsProfile (by linarith : a ≤ 1 - 2 * s - v)
  have hz₀ := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ le_rfl
  linarith

/-- Four terms of the trimmed prefix can complete a terminal term. -/
private theorem ten_side_high_last (hP : StandingProfile U S P a)
    (hs : s = 67 / 220) (ha : 1 / 7 ≤ a) (hb : a ≤ 37 / 220)
    (ht : t = (1 + a) / 4) (htail : P s - P t = s - t)
    (hm : (1 - 5 * a) / 8 ≤ P (1 / 2 - s)) : False := by
  have hp : 0 < P (1 / 2 - s) := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hbs, _, hpack, _, _, _, hfill⟩ :=
    T3.prefixLevBlock hP (by linarith : 0 ≤ 1 / 2 - s) hp
  have hdj : d * j ≤ 1 := by
    by_contra! h
    have h₂ : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 2 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₂ hp.le]
  have hd₁ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₁ := (Nat.le_mul_of_pos_left j hd).trans hdj
  obtain rfl : d = 1 := by omega
  obtain rfl : j = 1 := by omega
  norm_num at hpack
  let L := 2 * a + 2 * b - 2 * P (1 / 2 - s)
  obtain ⟨v, hv, hv'⟩ := exists_between (show t < min s (1 - L) by
    unfold L
    exact lt_min (by linarith) (by linarith))
  obtain ⟨u, hu', huv⟩ := exists_between hv
  have hvs := hv'.trans_le (min_le_left _ _)
  have hvl := hv'.trans_le (min_le_right _ _)
  have hp' : P u < P v := by
    linarith [Shared.profile_sub_le hP.toIsProfile hu'.le,
      Shared.profile_sub_le hP.toIsProfile hvs.le]
  obtain ⟨y, Y, hY, hY', hy, hlim⟩ := T3.exists_member_of_lt hP (by linarith) huv.le hp'
  have h := T3.word_le hP (hfill 4 (by decide)) (hy.mono fun _ h => ⟨h, Subsingleton.elim _ _⟩)
    hlim (by linarith)
  norm_num at h
  unfold L at hvl
  rcases h with h | h <;> linarith

/-- At scales at least 153/1100, equality requires the terminal interval. -/
theorem ten_side_high_large (D : TenSideHighData U S P a) (ha : 153 / 1100 ≤ a) :
    P (1 / 4) = 0 := by
  have hP := D.hP
  have hm := D.hm
  have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  apply hz
  by_contra! hb
  let t := (1 + a) / 4
  have ht : t = (1 + a) / 4 := rfl
  have ht₀ : 0 < t := by linarith
  have hpair : windowMass P a t ≤ a / 4 := by
    linarith [D.hpair t t ht₀.le ht₀.le (by linarith)]
  unfold windowMass at hpair
  rcases lt_or_ge a (1 / 7) with hlo | hlo
  · let r := 1 - 3 * a - t
    have hr : r = 1 - 3 * a - t := rfl
    have hx := leastPositive_actualPeriod hP (by linarith)
    have href := reflectRow hP.toIsProfile hP.omits hx (h := 1) le_rfl 4
      (bot := a) (top := t - a) (b := r) (t := 1 - 5 * a)
      (by linarith) (by linarith) (by linarith) (by linarith)
    norm_num at href
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at href
    have hhalf := T3.profile_sub_le_of_reflect (j := 3) (β := r) hP ht₀ (by linarith)
      (by norm_num; linarith)
    linarith [hz _ le_rfl,
      Shared.profile_sub_le hP.toIsProfile (show 1 - 5 * a ≤ 67 / 220 by linarith)]
  rw [hz _ (by linarith : t - a ≤ a), sub_zero] at hpair
  have hhi := ten_side_high_first hP D.hS rfl hm hb ht hpair
  have hfull : P (67 / 220) - P t = 67 / 220 - t := by
    linarith [Shared.profile_sub_le hP.toIsProfile (show t ≤ 67 / 220 by linarith)]
  exact ten_side_high_last hP rfl hlo hhi ht hfull
    (ten_side_high_trim hP rfl hlo hhi ht hfull hm)

end Erdos361.Reciprocal
