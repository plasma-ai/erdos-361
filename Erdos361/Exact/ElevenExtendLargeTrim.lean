module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Trimming the prefix by reflection below one third

The full terminal interval and a member of scale Y leave a gap
from 1 - 2s - Y to 1 - 2t - Y. With the least member this bounds
the loss in the trim. With the greatest remaining member it bounds
the maximum after trimming.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t : ℝ}

/-- Two terminal terms and one copy of the period exclude this interval. -/
private theorem eleven_extend_gap (hP : StandingProfile U S P a)
    (ht : 0 ≤ t) (hts : t < s) (htail : P s - P t = s - t)
    {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y) (h : 0 ≤ 1 - 2 * s - Y) :
    P (1 - 2 * t - Y) ≤ P (1 - 2 * s - Y) := by
  have hr := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 2) 1 ht hts.le
    h (by linarith : 1 - 2 * s - Y ≤ 1 - 2 * t - Y)
  norm_num at hr
  rw [max_eq_left (by linarith)] at hr
  linarith

/-- Reflection through omitted targets of limiting scale arbitrarily
close to the sum of the endpoints gives the half-width bound. -/
private theorem eleven_extend_half (hP : StandingProfile U S P a)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y ∧
      1 - u - v ≤ Y ∧ Y ≤ 1 - u - v + ε) : P v - P u ≤ (v - u) / 2 := by
  by_contra! hgt
  obtain ⟨y, Y, hy, hlo, hhi⟩ := h (P v - P u - (v - u) / 2) (by linarith)
  have hr := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 1) 1 hu huv hu huv
  norm_num at hr
  rw [max_eq_left (by linarith), max_eq_right (by linarith)] at hr
  linarith

private theorem eleven_extend_left (hP : StandingProfile U S P a)
    (ht : 0 < t) (hts : t < s) (htail : P s - P t = s - t) {ε : ℝ} (hε : 0 < ε) :
    ∃ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y ∧ t ≤ Y ∧ Y ≤ t + ε := by
  let v := min s (t + ε)
  have htv : t < v := lt_min hts (by linarith)
  have hv : P t < P v := by
    linarith [Shared.profile_sub_le hP.toIsProfile (show v ≤ s from min_le_left _ _)]
  obtain ⟨y, Y, hlo, hhi, hy, hlim⟩ := T3.exists_member_of_lt hP ht.le htv.le hv
  exact ⟨y, Y, ⟨hy, hlim, ht.trans_le hlo⟩, hlo, hhi.trans (min_le_right _ _)⟩

/-- Reflect the tail left after trimming. If the maximum of the trimmed
prefix exceeds half the double gap endpoint, a second reflection would
make the retained mass too small. -/
theorem eleven_extend_large_trim (hP : StandingProfile U S P a)
    (hl : 11 / 36 ≤ s) (hu : s ≤ 1 / 3) (ha : 1 / 7 ≤ a) (hb : a ≤ 1 / 6)
    (ht : t = (1 + a) / 4) (htail : P s - P t = s - t)
    (hm : s - 1 / 4 ≤ P s) : (1 - 5 * a) / 8 ≤ P (1 / 2 - s) := by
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

end Erdos361.Reciprocal
