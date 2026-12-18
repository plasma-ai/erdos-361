module

public import Erdos361.UpperBound.Rows.Row5.Assembly
public import Erdos361.UpperBound.General.OriginalRankReceiver
public import Erdos361.UpperBound.General.TruncatedPairs
import Erdos361.Certificates.Row5PairCaps.Data
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.OrderNineReceiver
import Erdos361.UpperBound.General.SaturatedPrimeReceiver
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.Rows.Row5.PairCapBounded
import Erdos361.UpperBound.Rows.Row5.PairCapLarge
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

import all Erdos361.UpperBound.Rows.Row23.WindowRows
import all Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Erdos361.Exact.FifthsBridgeFixed
import all Erdos361.Exact.FifthsBridgeRound

/-! # A rounded period at the fixed switch, including zero minimum -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem fifths_bridge_weak_pair {Y u v : ℝ} {y : ℕ → ℕ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (heq : P (59 / 140) = 1 / 10) (hy : IsActualPeriod U S y Y) (hY : Y ≤ 1 / 100)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hbudget : 2 * (u + v) ≤ 1 + Y) :
    windowMass P Y u + windowMass P Y v ≤ 7 * Y / 13 := by
  have ha := hy.pos
  have hsorted (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hbudget : 2 * (u + v) ≤ 1 + Y) :
      windowMass P Y u + windowMass P Y v ≤ 7 * Y / 13 := by
    by_contra! h
    let δ := windowMass P Y u + windowMass P Y v - Y / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith only [h, ha]
    have hexcess : Y / 13 < 2 * δ := by dsimp [δ]; linarith only [h]
    have hEven := hclass.mono fun n hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hn)
    obtain ⟨e, b, A, B, X, Z, θ, hx, he, ho, horder, hb₀, hA, hAB, hmiss, _, hcard, hX, hZ, hθ, hsat⟩ :=
      saturatedWindowPair_profile hP hEven hy hu huv hbudget (δ := δ) (by dsimp [δ]; ring) hδ
    have hb := hsat.mono fun _ hn => hn.1
    have hdiv := not_dvd_of_label hb₀ hb hclass
    have he₁₃ : e < 13 := by
      by_contra! hlargeOrder
      have he' : (13 : ℝ) ≤ e := by exact_mod_cast hlargeOrder
      have hmul := (le_div_iff₀ (by linarith only [hδ] : 0 < 2 * δ)).mp horder
      have hmul' := mul_le_mul_of_nonneg_right he' (by linarith only [hδ] : 0 ≤ 2 * δ)
      linarith only [hmul, hmul', hexcess]
    have he₉ : e = 9 := by
      interval_cases e <;> first | rfl | exact (hdiv (by decide)).elim | norm_num [Nat.odd_iff] at ho
    have htail (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c (1 / 2 - Y) := by
      apply labelTail_of_error hP.le_atTop hθ
      filter_upwards [hsat] with n hn w hw hcut
      have ht := mul_le_mul_of_nonneg_right (show u + v - 3 * Y / 2 ≤ 1 / 2 - Y by
        linarith only [hbudget]) (Nat.cast_nonneg n)
      exact hn.2.2 w (by rwa [hw]) (by linarith only [ht, hcut])
    subst e
    have h₃ := hclass.mono fun _ hn => (by decide : 3 ∣ 4620).trans hn
    have hbound := profile_le_of_orderNineSaturatedPair Shared.sumsetGrowth hP hy hX hZ
      (by linarith) h₃ hb hb₀ hA hAB hcard hmiss (hsat.mono fun _ hn => hn.2.1) hbudget
      (by linarith) htail
    linarith [profile_monotone hP.toIsProfile (by norm_num : (59 / 140 : ℝ) ≤ 11 / 26)]
  rcases le_total u v with h | h
  · exact hsorted u v hu h hbudget
  · rw [add_comm]
    exact hsorted v u hv h (by linarith)

theorem fifths_bridge_tiny (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 100) (heq : P (59 / 140) = 1 / 10) : False := by
  obtain ⟨y, Y, hy, hY⟩ : ∃ y Y, IsActualPeriod U S y Y ∧ Y ≤ 1 / 100 := by
    rcases ha.eq_or_lt with h | h
    · subst a
      obtain ⟨y, hy⟩ := T7.exists_period_of_zero hP hx (r := 1 / 100) (by norm_num)
      exact ⟨y, _, hy, le_rfl⟩
    exact ⟨_, _, leastPositive_actualPeriod hP h, ha'⟩
  have hpos := hy.pos
  let K := ⌊(12 / 35) / Y + 59 / 50⌋₊
  have h₁ : (K : ℝ) * Y ≤ 12 / 35 + 59 / 50 * Y := by
    have h : (K : ℝ) ≤ (12 / 35) / Y + 59 / 50 := Nat.floor_le (by positivity)
    rw [← sub_le_iff_le_add, le_div_iff₀ hpos] at h
    linarith
  have h₂ : 12 / 35 < ((K : ℝ) + 1 - 59 / 50) * Y := by
    rw [← div_lt_iff₀ hpos, lt_sub_iff_add_lt]
    exact Nat.lt_floor_add_one _
  let τ := min (59 / 140) ((1 + (2 * K - 1) * Y) / 4)
  have htop : 4 * τ ≤ 1 + (2 * K - 1) * Y := by
    linarith [show τ ≤ (1 + (2 * K - 1) * Y) / 4 from min_le_right _ _]
  have hp : 1 / 15 < τ - K * Y := by
    rw [lt_sub_iff_add_lt]
    exact lt_min (by linarith) (by linarith)
  have hq : τ - K * Y ≤ 2 / 25 := by linarith
  have hcost := fifths_bridge_fixed_lev (t := τ - K * Y) hP hclass heq
  have hrows := Row23.reversedPrefix_le (P := P) (τ := τ) (ρ := 7 / 13) K hpos.le
    (by linarith) (by
      intro u v hu hv _ _ huv
      rw [show (7 : ℝ) / 13 * Y = 7 * Y / 13 by ring]
      exact fifths_bridge_weak_pair hP hclass heq hy hY hu hv (by linarith))
  have hshell := profile_sub_le hP.toIsProfile (show τ ≤ 59 / 140 from min_le_left _ _)
  rcases min_choice (59 / 140) ((1 + (2 * K - 1) * Y) / 4) with h | h <;>
    change τ = _ at h <;> rcases fifths_bridge_short hp hq with h' | h' | h' | h' <;> linarith

end Erdos361.Reciprocal
