module

public import Erdos361.UpperBound.Rows.Row2.Tripled

import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Rows.Row20.ShortTripledEight
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-eight tripled cap for the fixed Row 2 cutoff -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row2

open Shared A15

/-- The projected rows through `T` and `V` have at most one fiber of `x / 8` points in each of
their labels modulo eight. -/
private theorem slot_excess_of_finite {S : AddSubmonoid ℕ} {x T V : ℕ} (hx : x ∈ S) (hx₀ : 0 < x)
    (hdiv : 8 ∣ x) {X Y : Finset (ZMod 8)}
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = X)
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = Y)
    (hex : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    8 * 179 < 500 * (X.card + Y.card) := by
  have hrow {W : ℕ} {Z : Finset (ZMod 8)}
      (hZ : (rowResidues S x W).image (ZMod.cast : ZMod x → ZMod 8) = Z) :
      (rowResidues S x W).card ≤ Z.card * (x / 8) := by
    rw [← sum_card_windowFiber (T := W) hx hx₀ hdiv, hZ, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun α _ => card_windowFiber_le_div (by decide) hdiv W α
  have hrows : (rowResidues S x T).card + (rowResidues S x V).card ≤ (X.card + Y.card) * (x / 8) := by
    have := hrow hX
    have := hrow hY
    rw [add_mul]
    omega
  have hdiv' : ((8 * (x / 8) : ℕ) : ℝ) = x := by exact_mod_cast Nat.mul_div_cancel' hdiv
  have hrows' : ((rowResidues S x T).card : ℝ) + (rowResidues S x V).card ≤
      ((X.card + Y.card) * (x / 8) : ℕ) := by exact_mod_cast hrows
  have hlt : ((8 * 179 * (x / 8) : ℕ) : ℝ) < ((500 * (X.card + Y.card) * (x / 8) : ℕ) : ℝ) := by
    push_cast at hdiv' hrows' ⊢
    nlinarith only [hex, hdiv', hrows']
  exact Nat.lt_of_mul_lt_mul_right (a := x / 8) (by exact_mod_cast hlt)

/-- At order eight a violation of the rate `179/500` supplies the actual order-eight pair,
whose physical comparison bounds the anchor mass by the benchmark. -/
theorem remainingTripledCaps : RemainingTripledCaps := by
  intro U S P a t u e T V hP hS hal har hex _ _ huc _ he _ hV hzT hzV hcases
  rw [RemainingTripledOrder] at he
  subst he
  by_contra! hviol
  have ha₀ : 0 < a := (by norm_num [shortEnd] : (0 : ℝ) < shortEnd).trans_le hal
  have hx := minimumPeriod hP (hS.mono fun _ h => h.2) ha₀
  have hmass := (hzT.add hzV).sub (hx.tendsto.const_mul (179 / 500 : ℝ))
  have hfinite : ∀ᶠ n : ℕ in U, (179 / 500 : ℝ) * leastPositive (S n) <
      ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) +
        (rowResidues (S n) (leastPositive (S n)) (V n)).card := by
    filter_upwards [hmass.eventually (lt_mem_nhds (sub_pos.mpr hviol)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hgt hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hgt' := sub_pos.mp hgt
    rwa [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hn'] at hgt'
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ :=
    exists_fixed_tripled_labels (hcases.mono fun _ h => h.2.2.1)
  have hslot : 8 * 179 < 500 * (X.card + Y.card) := by
    obtain ⟨n, hn, hlab, hfin⟩ := (hS.and (hlabels.and hfinite)).exists
    exact slot_excess_of_finite (leastPositive_mem hn.2) hn.2 hlab.1 hlab.2.2.1 hlab.2.2.2 hfin
  let Q : Row20.ActualOrderEightPair U S u :=
    ⟨T, V, b, X, Y, hX, hY, hmiss, haper, hslot, hV, hlabels,
      hcases.mono fun _ h => ⟨h.1, h.2.1⟩, hfinite⟩
  have hclass : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    hS.mono fun _ h => ⟨(by norm_num : 420 ∣ 4620).trans h.1, h.2⟩
  have h := Q.profile_le hP hclass (har.trans_eq (by norm_num [highStart, Row20.highStart]))
    (huc.trans (by norm_num [cutoff, Row20.right]))
  simp only [Row20.anchor, Row20.benchmark, cutoff, bound] at h hex
  linarith only [h, hex]

end Erdos361.Row2
