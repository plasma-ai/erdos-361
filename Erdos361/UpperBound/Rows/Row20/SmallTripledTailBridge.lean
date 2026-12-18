module

public import Erdos361.UpperBound.Anchors.A15.TripledTailLimits

import Mathlib.Tactic.Linarith

/-! # From finite excess in units of the period to physical tails -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A15

/-- Finite excess measured against the actual period supplies full core
tails even if that period has zero limiting scale. -/
theorem repeated_core_profile_tails_of_finite_excess {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {x T V : ℕ → ℕ} {a H rate : ℝ} {e : ℕ}
    {X Y : Finset (ZMod e)} (he : 0 < e) (hl : (U : Filter ℕ) ≤ atTop)
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a)) (hH : (1 + a) / 3 ≤ H)
    (hQ : ∀ᶠ n : ℕ in U, x n ∈ S n ∧ 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = X ∧
      (rowResidues (S n) (x n) (V n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Y)
    (hbudget : ∀ᶠ n : ℕ in U, 3 * (T n + V n) + 1 ≤ n + x n)
    (hrank : (X.card : ℝ) + Y.card - 1 ≤ rate * e)
    (hviol : ∀ᶠ n : ℕ in U, rate * x n <
      ((rowResidues (S n) (x n) (T n)).card : ℝ) + (rowResidues (S n) (x n) (V n)).card)
    {k : ℕ} (hk : 0 < k) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
    ProfileTail U S (1 : ZMod e) r (k * H) := by
  intro ε hε
  have heN := (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl
  have hlim : Tendsto (fun n : ℕ => (k : ℝ) * ((1 + (x n : ℝ) / n) / 3 + (e : ℝ) / n))
      U (𝓝 ((k : ℝ) * ((1 + a) / 3))) := by
    simpa only [add_zero] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).add hx).div_const 3).add heN).const_mul (k : ℝ)
  have hlt : (k : ℝ) * ((1 + a) / 3) < (k : ℝ) * H + ε := by
    linarith only [hε, mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) k)]
  filter_upwards [hQ, hbudget, hviol, hl (eventually_gt_atTop 0), hlim.eventually (gt_mem_nhds hlt)]
    with n hn hbud hv hn₀ hlimₙ z hz hz'
  obtain ⟨hxm, hx₀, hdiv, hX, hY⟩ := hn
  have hrank' : (((X.card + Y.card : ℕ) : ℝ) - 1) ≤ rate * e := by
    push_cast
    exact hrank
  have hcard : ((rowResidues (S n) (x n) (T n)).image
      (ZMod.cast : ZMod (x n) → ZMod e)).card +
      ((rowResidues (S n) (x n) (V n)).image (ZMod.cast : ZMod (x n) → ZMod e)).card =
        X.card + Y.card := by rw [hX, hY]
  obtain ⟨D, hD, -, hh⟩ := tripled_pair_holes hxm hx₀ he hdiv hcard hrank' hv
  have holes (α : ZMod e) (hα : α ∈ X) (β : ZMod e) (hβ : β ∈ Y) :
      windowHoles (S n) (x n) e (T n) α + windowHoles (S n) (x n) e (V n) β < x n / e :=
    (hh α (hX.symm ▸ hα) β (hY.symm ▸ hβ)).trans_lt hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hb : (3 : ℝ) * ((T n : ℝ) + V n) ≤ n + x n := by
    exact_mod_cast (show 3 * (T n + V n) ≤ n + x n by omega)
  have hb' : ((T n : ℝ) + V n) / n ≤ (1 + (x n : ℝ) / n) / 3 := by
    have hm := div_le_div_of_nonneg_right hb hn'.le
    rw [mul_div_assoc, add_div, add_div, div_self hn'.ne'] at hm
    rw [add_div]
    linarith only [hm]
  have hf : (k : ℝ) * (((T n : ℝ) + V n + e) / n) < (k : ℝ) * H + ε := calc
    _ = (k : ℝ) * (((T n : ℝ) + V n) / n + (e : ℝ) / n) := by rw [add_div]
    _ ≤ (k : ℝ) * ((1 + (x n : ℝ) / n) / 3 + (e : ℝ) / n) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb']) (Nat.cast_nonneg _)
    _ < _ := hlimₙ
  rw [← mul_div_assoc] at hf
  have hsum := ((div_lt_iff₀ hn').mp hf).le.trans hz'
  have hcut : k * (T n + V n + e) ≤ z := by exact_mod_cast hsum
  exact repeated_core_tail hxm he hdiv hk holes hr z (by simpa only [one_mul] using hz) hcut

end Erdos361.A15
