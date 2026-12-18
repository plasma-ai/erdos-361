module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row20.ShortTripledEightWidths
import Erdos361.UpperBound.Rows.Row26.TripledEight
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict order-eight comparison at the anchor

The order-eight estimate extends to every minimum scale below
21/500. Apply it just beyond three tenths, where its upper bound
is still strictly below the benchmark at the anchor.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row26

private theorem two_band_eight_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s u : ℝ} (Q : Row20.ActualOrderEightPair U S u) (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx₀ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : a < 21 / 500) (hs₀ : 3 / 10 < s) (hs₁ : s ≤ 43 / 140) (hu : u ≤ s) :
    8 * P s ≤ 7 * s / 2 - 5 / 8 := by
  obtain ⟨hb, hX, hcard, -, hcomp4⟩ := Q.orderEight_labels h420
  let x (n : ℕ) := leastPositive (S n)
  have hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := Q.labels.mono fun _ h => h.2.1.trans hb
  have hmod : ∀ᶠ n : ℕ in U, (x n : ZMod 8) = 0 :=
    Q.labels.mono fun _ h => (ZMod.natCast_eq_zero_iff _ _).mpr h.1
  have hpos := hP.le_atTop (eventually_ge_atTop 100)
  have hxU : ∀ᶠ n : ℕ in U, 500 * x n ≤ 21 * n := by
    filter_upwards [hP.scale.eventually (gt_mem_nhds ha),
      hpos] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h' := (div_lt_iff₀ hn₀').mp h
    exact_mod_cast (show (500 : ℝ) * x n ≤ 21 * n by linarith only [h'])
  have hT : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hlarge : ∀ᶠ n : ℕ in U, ⌊s * n⌋₊ + 2 * Q.larger n ≤ n := by
    have h := (hT.add (Q.larger_limit.const_mul 2)).eventually
      (gt_mem_nhds (show s + 2 * u < 1 by linarith))
    filter_upwards [h, hpos] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h' : ((⌊s * n⌋₊ + 2 * Q.larger n : ℕ) : ℝ) / n < 1 := by
      push_cast
      rwa [add_div, mul_div_assoc]
    exact_mod_cast ((div_lt_one hn₀').mp h').le
  have hgap : ∀ᶠ n : ℕ in U, 2 * ⌊s * n⌋₊ + (Q.smaller n + Q.larger n) ≤ n ∧
      4 * ⌊(1 / 4 : ℝ) * n⌋₊ + 2 * x n + (Q.smaller n + Q.larger n) ≤ n + 2 * ⌊s * n⌋₊ ∧
      5 * ⌊s * n⌋₊ ≤ 3 * n := by
    filter_upwards [Q.budget, hxU, hpos] with n hbu hxn hn₀
    have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn₀
    have hTn := Nat.floor_le (mul_nonneg (by linarith : (0 : ℝ) ≤ s) (Nat.cast_nonneg (α := ℝ) n))
    have hTn' := Nat.lt_floor_add_one (s * n)
    have hLn := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (Nat.cast_nonneg (α := ℝ) n))
    have hbu' : (3 : ℝ) * (Q.smaller n + Q.larger n) + 1 ≤ n + x n := by exact_mod_cast hbu.2
    have hxn' : (500 : ℝ) * x n ≤ 21 * n := by exact_mod_cast hxn
    have hsn := mul_le_mul_of_nonneg_right hs₁ (Nat.cast_nonneg (α := ℝ) n)
    have hsn' := mul_le_mul_of_nonneg_right hs₀.le (Nat.cast_nonneg (α := ℝ) n)
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast (show (2 : ℝ) * ⌊s * n⌋₊ + (Q.smaller n + Q.larger n) ≤ n by
        linarith only [hTn, hbu', hxn', hsn, hn'])
    · exact_mod_cast (show (4 : ℝ) * ⌊(1 / 4 : ℝ) * n⌋₊ + 2 * x n + (Q.smaller n + Q.larger n) ≤
          n + 2 * ⌊s * n⌋₊ by linarith only [hTn', hLn, hbu', hxn', hsn', hn'])
    · exact_mod_cast (show (5 : ℝ) * ⌊s * n⌋₊ ≤ 3 * n by linarith only [hTn, hsn, hn'])
  have hzero (htail : ∀ᶠ n : ℕ in U, ∀ z : ℕ, Q.smaller n + Q.larger n ≤ z →
      (z : ZMod 8) = 0 → z ∈ S n) : 8 * P s ≤ 7 * s / 2 - 5 / 8 := by
    have h := profile_le_of_zeroTail hP (by linarith) hx₀ hmod hn (hgap.mono fun _ h => ⟨h.1, h.2.1⟩)
      htail
    linarith only [h, hs₀]
  rcases hcard with h2 | h3
  · apply hzero
    filter_upwards [hx₀, Q.labels, Q.budget, Q.finite_excess] with n hp hQ hbu hex
    exact three_slots_zero_tail (Row2.leastPositive_mem hp) hp hQ.1 hbu.1 (hQ.2.2.1.trans hX)
      hQ.2.2.2 h2 hex
  obtain ⟨r, q, hY, hne, hcomp, hr, hq⟩ := Q.exists_orderEight_support h420 h3
  have hcases : ∀ᶠ n : ℕ in U,
      (∀ z : ℕ, Q.smaller n + Q.larger n ≤ z → (z : ZMod 8) = 0 → z ∈ S n) ∨
      (∀ z : ℕ, 2 * Q.larger n ≤ z → (z : ZMod 8) ∈ ({0, r, q} : Finset (ZMod 8)) + {0, r, q} →
        z ∈ S n) ∨ ThinTails (S n) n (Q.smaller n) (Q.larger n) r q := by
    filter_upwards [hP.omits, hx₀, hxU, hn, Q.labels, Q.budget, Q.finite_excess] with
      n hom hp hpU hbn hQ hbu hex
    have hpS := Row2.leastPositive_mem hp
    have hXn := hQ.2.2.1.trans hX
    rcases four_slots_tails hom hpS hp hQ.1 hbn hbu.1 hXn (hQ.2.2.2.trans hY) hne hr hq
      hex with h | h | thin
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (thinTails_of_thinZero thin hpS hp hQ.1 hpU hbu.2 hXn hr hq hne hcomp))
  rcases Ultrafilter.eventually_or.mp hcases with hzero' | hother
  · exact hzero hzero'
  rcases Ultrafilter.eventually_or.mp hother with hdouble | hthin
  · have h := profile_le_of_doubleTails hP (by linarith) hu hr hq hne hcomp hn Q.larger_limit hlarge
      hdouble
    linarith only [h, hs₀]
  have hu₀ : (1 / 5 : ℝ) ≤ u := by
    apply ge_of_tendsto Q.larger_limit
    filter_upwards [hthin, Q.budget, hP.le_atTop (eventually_gt_atTop 0)] with n h hb' hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hle : (n : ℝ) ≤ 5 * Q.larger n := by
      exact_mod_cast (show n ≤ 5 * Q.larger n by have := h.height; omega)
    exact (le_div_iff₀ hn₀').mpr (by linarith only [hle])
  have hno : (4 : ZMod 8) ∉ Q.rightLabels := by
    have h := hcomp4 0 Q.right_zero
    rw [sub_zero] at h
    exact h
  have hlate : ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) ⌊s * n⌋₊ 8 4, Q.larger n ≤ z := by
    filter_upwards [Q.labels] with n hQ z hz
    by_contra! hbad
    have hzM := Shared.mem_labelMembers.mp hz
    have hzP := natCast_mem_rowResidues (x := x n) hzM.2.1 hbad.le
    have hrow : (z : ZMod 8) ∈ Q.rightLabels := by
      rw [← hQ.2.2.2]
      exact Finset.mem_image.mpr ⟨_, hzP, ZMod.cast_natCast hQ.1 z⟩
    exact hno (hzM.2.2 ▸ hrow)
  exact profile_le_of_thinTails hP hs₀ (by linarith) hu hu₀ hr hq hne hcomp hn
    Q.larger_limit (by
      filter_upwards [hgap, hlarge] with n hg hl
      exact ⟨by omega, hl, hg.2.2⟩) hthin hlate

theorem two_band_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a u : ℝ} (Q : Row20.ActualOrderEightPair U S u) (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha : a ≤ Row20.highStart)
    (hu : u ≤ Row20.right) : P Row20.anchor < Row20.benchmark := by
  have h := two_band_eight_bound Q hP (hS.mono fun _ h => h.1) (hS.mono fun _ h => h.2)
    (ha.trans_lt (by norm_num [Row20.highStart])) (s := 301 / 1000)
    (by norm_num) (by norm_num) (hu.trans (by norm_num [Row20.right]))
  have hm := profile_monotone hP.toIsProfile (by norm_num [Row20.anchor] :
    Row20.anchor ≤ 301 / 1000)
  unfold Row20.benchmark
  linarith only [hm, h]

end Erdos361.Reciprocal
