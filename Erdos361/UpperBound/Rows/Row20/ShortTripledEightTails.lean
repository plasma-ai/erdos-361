module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledEightWidths

import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tails from the actual order-eight projected pair -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20

open Shared A15

private theorem orderEight_hole_budget {S : AddSubmonoid ℕ} {x T V : ℕ} (hx : x ∈ S) (hx₀ : 0 < x)
    (hdiv : 8 ∣ x) {Y : Finset (ZMod 8)}
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = Y)
    (hex : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    (500 : ℝ) * ((windowHoles S x 8 T 0 : ℝ) + (∑ r ∈ Y, windowHoles S x 8 V r : ℕ)) <
      (500 * (1 + (Y.card : ℝ)) - 1432) * ((x / 8 : ℕ) : ℝ) := by
  have hLeft := sum_windowHoles (T := T) hx hx₀ (by decide : 0 < 8) hdiv
  have hRight := sum_windowHoles (T := V) hx hx₀ (by decide : 0 < 8) hdiv
  rw [hX, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at hLeft
  rw [hY] at hRight
  have hdiv' : (8 : ℝ) * ((x / 8 : ℕ) : ℝ) = x := by exact_mod_cast Nat.mul_div_cancel' hdiv
  rw [Nat.cast_sum]
  nlinarith only [hLeft, hRight, hdiv', hex]

private theorem mixed_odd_forces_height {S : AddSubmonoid ℕ} {n x T V : ℕ} {r : ZMod 8}
    (hom : n ∉ S) (hx : x ∈ S) (hdiv : 8 ∣ x) (hb : (n : ZMod 8) = 4)
    (hr : r ∈ (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8)) (hword : (4 : ZMod 8) * r = 4)
    (hholes : windowHoles S x 8 T 0 + windowHoles S x 8 V r < x / 8) : n < T + 4 * V := by
  by_contra! hle
  obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp hr
  obtain ⟨z, hzS, hzV, rfl⟩ := exists_row_member hq
  rw [ZMod.cast_natCast hdiv] at hqr
  have hfit : 3 * z ≤ n := by omega
  have hz : ((n - 3 * z : ℕ) : ZMod 8) = (0 : ZMod 8) + r := by
    rw [Nat.cast_sub hfit, Nat.cast_mul, hb, hqr, ← hword]
    norm_num
    ring
  have hfill := pair_tail_of_holes hx (by decide : 0 < 8) hdiv hholes hz (by omega)
  have h3z : 3 * z ∈ S := by simpa [nsmul_eq_mul] using nsmul_mem hzS 3
  exact hom (by simpa [Nat.add_sub_of_le hfit] using S.add_mem h3z hfill)

private theorem zero_tail_of_small_double {S : AddSubmonoid ℕ} {n x T V : ℕ}
    (hx : x ∈ S) (hdiv : 8 ∣ x) (hxU : 500 * x ≤ 21 * n)
    (hbudget : 3 * (T + V) + 1 ≤ n + x) (hheight : n < T + 4 * V)
    (hholes : windowHoles S x 8 T 0 + windowHoles S x 8 T 0 < x / 8) : EightZeroTail S n := by
  intro z hz hzr
  apply pair_tail_of_holes hx (by decide : 0 < 8) hdiv hholes (by simpa using hzr)
  omega

/-- The three-slot branch has an ordinary zero tail. -/
theorem orderEight_three_slots_tail {S : AddSubmonoid ℕ} {n x T V : ℕ} {Y : Finset (ZMod 8)}
    (hom : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x) (hxU : 500 * x ≤ 21 * n)
    (hb : (n : ZMod 8) = 4) (hbudget : 3 * (T + V) + 1 ≤ n + x)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = Y)
    (hY₀ : 0 ∈ Y) (hcard : Y.card = 2) (hodd : ∀ r ∈ Y, r ≠ 0 → (4 : ZMod 8) * r = 4)
    (hex : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) : EightZeroTail S n := by
  have hErase : (Y.erase 0).card = 1 := by rw [Finset.card_erase_of_mem hY₀, hcard]
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < (Y.erase 0).card by omega)
  obtain ⟨hr₀, hrY⟩ := Finset.mem_erase.mp hr
  have hD := orderEight_hole_budget hx hx₀ hdiv hX hY hex
  rw [hcard] at hD
  norm_num at hD
  have hDN : 500 * (windowHoles S x 8 T 0 + ∑ q ∈ Y, windowHoles S x 8 V q) < 68 * (x / 8) := by
    exact_mod_cast hD
  have hrD : windowHoles S x 8 V r ≤ ∑ q ∈ Y, windowHoles S x 8 V q :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hrY
  have hRJ : r ∈ (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) := by rwa [hY]
  have hcut := mixed_odd_forces_height (T := T) hom hx hdiv hb hRJ (hodd r hrY hr₀) (by omega)
  exact zero_tail_of_small_double hx hdiv hxU hbudget hcut (by omega)

/-- The four-slot branch can leave both zero slots thin. The other two slots
then supply all odd and even tails, and the smaller row exceeds `91/250` of
the zero fiber. -/
structure EightThinZero (S : AddSubmonoid ℕ) (n x T V : ℕ) (r s : ZMod 8) : Prop where
  height : n < T + 4 * V
  small_density : 91 * (x / 8) < 250 * (rowResidues S x T).card
  left_r : windowHoles S x 8 T 0 + windowHoles S x 8 V r < x / 8
  left_s : windowHoles S x 8 T 0 + windowHoles S x 8 V s < x / 8
  double_r : windowHoles S x 8 V r + windowHoles S x 8 V r < x / 8
  double_s : windowHoles S x 8 V s + windowHoles S x 8 V s < x / 8

/-- The four-slot branch splits into an ordinary zero tail, a doubled larger
support, or two thin zero slots with dense odds. -/
theorem orderEight_four_slots_tails {S : AddSubmonoid ℕ} {n x T V : ℕ} {r s : ZMod 8}
    (hom : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x) (hxU : 500 * x ≤ 21 * n)
    (hb : (n : ZMod 8) = 4) (hbudget : 3 * (T + V) + 1 ≤ n + x)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = {0, r, s})
    (hne : r ≠ s) (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4)
    (hex : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    EightZeroTail S n ∨ (∀ z : ℕ, 2 * V ≤ z → (z : ZMod 8) ∈
      ({0, r, s} : Finset (ZMod 8)) + {0, r, s} → z ∈ S) ∨ EightThinZero S n x T V r s := by
  have hr₀ : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    exact (by decide : (0 : ZMod 8) ≠ 4) hr
  have hs₀ : s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    exact (by decide : (0 : ZMod 8) ≠ 4) hs
  let φ := x / 8
  let c := windowHoles S x 8 T 0
  let d := windowHoles S x 8 V 0
  let f := windowHoles S x 8 V r
  let g := windowHoles S x 8 V s
  have hcard : ({0, r, s} : Finset (ZMod 8)).card = 3 := by simp [Ne.symm hr₀, Ne.symm hs₀, hne]
  have hsum : (∑ q ∈ ({0, r, s} : Finset (ZMod 8)), windowHoles S x 8 V q) = d + f + g := by
    simp [d, f, g, Ne.symm hr₀, Ne.symm hs₀, hne, add_assoc]
  have hD := orderEight_hole_budget hx hx₀ hdiv hX hY hex
  rw [hcard, hsum] at hD
  norm_num at hD
  have hDN : 500 * (c + (d + f + g)) < 568 * φ := by exact_mod_cast hD
  have hD' : 500 * (c + d + f + g) < 568 * φ := by simpa only [add_assoc] using hDN
  by_cases hall : 2 * d < φ ∧ 2 * f < φ ∧ 2 * g < φ
  · refine Or.inr (Or.inl fun z hz hzr => ?_)
    have hhalf (q : ZMod 8) (hq : q ∈ ({0, r, s} : Finset (ZMod 8))) : 2 * windowHoles S x 8 V q < φ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with h | h | h <;> rw [h]
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    obtain ⟨q, hq, v, hv, hqv⟩ := Finset.mem_add.mp hzr
    exact pair_tail_of_holes (T := V) (V := V) hx (by decide : 0 < 8) hdiv
      (by have := hhalf q hq; have := hhalf v hv; omega) hqv.symm (by omega)
  have hthin : φ ≤ 2 * d ∨ φ ≤ 2 * f ∨ φ ≤ 2 * g := by omega
  have hmix : c + f < φ ∨ c + g < φ := by omega
  have hcut : n < T + 4 * V := by
    rcases hmix with h | h
    · exact mixed_odd_forces_height (T := T) hom hx hdiv hb (by rw [hY]; simp) hr h
    · exact mixed_odd_forces_height (T := T) hom hx hdiv hb (by rw [hY]; simp) hs h
  by_cases hc : c + c < φ
  · exact Or.inl (zero_tail_of_small_double hx hdiv hxU hbudget hcut hc)
  by_cases hcd : c + d < φ
  · refine Or.inl fun z hz hzr => ?_
    exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hcd (by simpa using hzr) (by omega)
  have hd : φ ≤ 2 * d := by omega
  have hcount := sum_card_windowFiber (T := T) hx hx₀ hdiv
  rw [hX, Finset.sum_singleton] at hcount
  have hcCount : c + (rowResidues S x T).card = φ := by
    have hle := card_windowFiber_le_div (S := S) (by decide : 0 < 8) hdiv T (0 : ZMod 8)
    dsimp [c, windowHoles, φ]
    omega
  exact Or.inr (Or.inr ⟨hcut, by omega, by omega, by omega, by omega, by omega⟩)

end Erdos361.Row20
