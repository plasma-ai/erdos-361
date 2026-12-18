module

public import Erdos361.UpperBound.Rows.T3.SmallTicket
import Erdos361.Certificates.T3PairRanks.Cover
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T1.RankProfile
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Reversed windows at the endpoint 11/24 -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared T3

/-- A small positive minimum forces a pair above half a period. The strict
remainder bound leaves room to shorten the trim while keeping both budgets. -/
private theorem seven_end_reverse {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (ha' : a ≤ 1 / 16) (hm : 1 / 8 ≤ P (11 / 24)) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ 2 * (u + v) ≤ 1 + a ∧ u + v - 3 * a / 2 ≤ 9 / 20 ∧
      a / 2 < windowMass P a u + windowMass P a v := by
  generalize hs : (11 / 24 : ℝ) = s at hm
  set k := ⌊s / a⌋₊
  set r := s - k * a with hr
  have hka : (k : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (by rw [← hs]; positivity))
  have hkr : s < (k + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hr₀ : 0 ≤ r := by linarith
  have hra : r < a := by linarith
  set δ := r / 4 + 1 / 96 - (a - r) / 8 with hδ
  have hδ₀ : 0 ≤ δ := by linarith
  by_contra! hno
  have hpair (u v : ℝ) (huv : u ≤ v) (hv : v ≤ s)
      (hsum : u + v = 2 * (s - δ) - ((k : ℝ) - 1) * a) :
      windowMass P a u + windowMass P a v ≤ a / 2 := by
    rcases lt_or_ge u 0 with hu | hu
    · rw [windowMass, profileZeroBelowScale U S P a hP.toIsProfile hP.scale u (by linarith),
        profileZeroBelowScale U S P a hP.toIsProfile hP.scale (u - a) (by linarith),
        sub_self, zero_add]
      exact windowMass_le_half hP ha (by linarith)
    exact hno u v hu huv (by linarith) (by linarith)
  have hp : ∀ i < k, windowMass P a (s - δ - i * a) +
      windowMass P a (s - δ - ((k - 1 - i : ℕ) : ℝ) * a) ≤ a / 2 := by
    intro i hi
    have hsum := reversePair_sum (a := a) (c := s - δ) hi
    have hle (j : ℕ) : s - δ - j * a ≤ s := by
      linarith [show 0 ≤ (j : ℝ) * a by positivity]
    rcases le_total (s - δ - i * a) (s - δ - ((k - 1 - i : ℕ) : ℝ) * a) with h | h
    · exact hpair _ _ h (hle _) hsum
    · rw [add_comm]
      exact hpair _ _ h (hle _) ((add_comm _ _).trans hsum)
  have hbound := profile_le_of_reversePairs_trim hP hδ₀ (by linarith) hp
  linarith

/-- The saturated rank bound leaves a deficit of at least `a/e` at every
order `e ≥ 11`. Thus only seven and nine can remain. -/
theorem seven_end_small_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (ha : 0 < a) (ha' : a ≤ 1 / 16) (hm : 1 / 8 ≤ P (11 / 24)) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), (e = 7 ∨ e = 9) ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      ∀ r ∈ C, LabelTail U S e r (11 / 24) := by
  classical
  obtain ⟨u, v, hu, huv, hbud, htail, hgt⟩ := seven_end_reverse hP ha ha' hm
  obtain ⟨e, b, A, B, _, _, θ, _, he, hodd, _, hb₀, hA, hAB, hmiss, _, hcard, _, _, hθ, hev⟩ :=
    saturatedWindowPair_profile hP
      (h30.mono fun _ h => even_iff_two_dvd.mpr ((by decide : 2 ∣ 30).trans h))
      (leastPositive_actualPeriod hP ha) hu huv hbud
      (show windowMass P a u + windowMass P a v =
        a / 2 + (windowMass P a u + windowMass P a v - a / 2) by ring) (by linarith)
  have : NeZero e := ⟨he.ne'⟩
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hev.mono fun _ h => h.1
  have he30 : ¬ e ∣ 30 := by
    intro hd
    obtain ⟨n, hn, hbn⟩ := (h30.and hb).exists
    exact hb₀ (by rw [← hbn, ZMod.natCast_eq_zero_iff]; exact hd.trans hn)
  have hC : (0 : ZMod e) ∈ A + B := by simpa using Finset.add_mem_add hA (hAB hA)
  have hlabels {t : ℝ} (ht : 9 / 20 ≤ t) (r : ZMod e) (hr : r ∈ A + B) :
      LabelTail U S e r t := by
    intro ε hε
    filter_upwards [hev, hθ.eventually (gt_mem_nhds hε), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hθn hn₀ z hz hcut
    refine hn.2.2 z (hz ▸ hr) (le_trans ?_ hcut)
    have hle := mul_le_mul_of_nonneg_right (htail.trans ht) (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hle, (div_lt_iff₀ (Nat.cast_pos.mpr hn₀)).mp hθn]
  refine ⟨e, b, A + B, ?_, hb, hC, hcard, hmiss, hlabels (by norm_num)⟩
  by_cases he11 : 11 ≤ e
  · obtain ⟨m, z, hm', hcount, hcost⟩ := T1.saturated_rank_profile_of_tail (c := 11 / 24)
      (ℓ := 11 / 20) hP h30 ha.le (by linarith) (by norm_num) (by norm_num) (by norm_num)
      hb (A + B) hC hcard hmiss (hlabels (by norm_num))
    have hbound := Certificates.T3PairRanks.pairCap_rank_bound he11 (Nat.odd_iff.mp hodd)
      he30 hm' (by norm_num) le_rfl le_rfl hcost
    linarith only [hcount, hbound, ha, mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg e)]
  have horders : ∀ d ≤ 10, d % 2 = 1 → ¬ d ∣ 30 → d = 7 ∨ d = 9 := by decide
  exact horders e (by omega) (Nat.odd_iff.mp hodd) he30

end Erdos361.Reciprocal
