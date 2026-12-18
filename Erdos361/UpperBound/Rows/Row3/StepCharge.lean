module

public import Erdos361.UpperBound.Rows.T6.DenseMass
import Erdos361.UpperBound.Rows.Row13.EarlyCharge
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row 3: the zero-label charge of the step doubled pair

Let three copies of an occupied label `r` hit the target. The members of the zero class below
`c n` and the complements `n - z₁ - z₂ - z₃` of sums of three members of the label below `c n`
are disjoint, since `n ∉ S_n` (`row13_early_reflection`). The complements lie in the zero class
below `max(c, 1 - 3 height r) n`, so `mass 0 + 3 mass r ≤ max(c, 1 - 3 height r)`, which is `c`
when `3 height r + c > 1`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row3

open Shared T6

/-- **The zero-label charge.** If `3 r` is the target and `3 height r + c > 1`, then
`mass 0 + 3 mass r ≤ c`, at `c = 67/220`. -/
theorem step_zero_charge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {e u b r : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a (67 / 220) e u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod e)) (hr : r ∈ E)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e)) (hhit : (3 * r) % e = b)
    (hheight : 1 < 3 * D.height r + 67 / 220) : D.mass 0 + 3 * D.mass r ≤ 67 / 220 := by
  let v : ZMod e := (u : ZMod e)⁻¹ * (r : ZMod e)
  let B : ℕ → ℕ := fun n => ⌊(67 / 220 : ℝ) * n⌋₊
  have hns := hP.le_atTop (eventually_gt_atTop 0)
  have hθ (x : ℝ) : Tendsto (fun n : ℕ => x / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
  have hcut : Tendsto (fun n => (B n : ℝ) / n) U (𝓝 (67 / 220)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 67 / 220)))
  have hsub : Tendsto (fun n => ((n - 3 * D.first r n : ℕ) : ℝ) / n) U
      (𝓝 (max (1 - 3 * D.height r) 0)) := by
    refine ((tendsto_const_nhds.sub ((D.first_limit r hr).const_mul 3)).max
      tendsto_const_nhds).congr' ?_
    filter_upwards [hns] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [natCast_sub_eq_max, Nat.cast_mul, ← max_div_div_right hn'.le, zero_div, sub_div,
      div_self hn'.ne', mul_div_assoc, Nat.cast_ofNat]
  have hmax : Tendsto (fun n => ((max (B n) (n - 3 * D.first r n) : ℕ) : ℝ) / n) U
      (𝓝 (max (67 / 220) (max (1 - 3 * D.height r) 0))) := by
    refine (hcut.max hsub).congr' ?_
    filter_upwards [hns] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.cast_max, max_div_div_right hn'.le]
  have hleft : Tendsto (fun n => (e : ℝ) * (labelMembers (S n) (B n) e 0).card / n +
      3 * ((e : ℝ) * (labelMembers (S n) (B n) e v).card / n)) U
      (𝓝 (D.mass 0 + 3 * D.mass r)) := by
    have h0 := D.mass_limit 0
    simp only [Nat.cast_zero, mul_zero] at h0
    exact h0.add ((D.mass_limit r).const_mul 3)
  refine (le_of_tendsto_of_tendsto hleft (hmax.add (hθ (4 * e))) ?_).trans ?_
  · filter_upwards [hns, hP.omits, hb, D.first_mem_min r hr] with n hn hnS hbn hfirst
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hv : 3 • v = (n : ZMod e) := by
      have h3 : ((3 * r : ℕ) : ZMod e) = (b : ZMod e) := by rw [← ZMod.natCast_mod, hhit]
      rw [nsmul_eq_mul, Nat.cast_ofNat]
      calc (3 : ZMod e) * ((u : ZMod e)⁻¹ * r) = (u : ZMod e)⁻¹ * ((3 * r : ℕ) : ZMod e) := by
            push_cast
            ring
        _ = (u : ZMod e)⁻¹ * ((u : ZMod e) * n) := by rw [h3, hbn]
        _ = n := by rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
    have hupper : 3 * B n + 0 ≤ n := by
      have h := Nat.floor_le (show (0 : ℝ) ≤ 67 / 220 * n by positivity)
      have h3 : ((3 * B n : ℕ) : ℝ) ≤ n := by
        push_cast
        linarith only [h, hn'.le]
      have h3' := Nat.cast_le.mp h3
      omega
    have hcount := row13_early_reflection (E := B n) (L := 0) hnS (by norm_num : 0 < 3) hv hupper
      (fun z hz => hfirst.2 z hz) (fun _ _ => Nat.zero_le _)
    have hX : (0 : ℤ) ≤ ((max (B n) (n - 3 * D.first r n) : ℕ) : ℤ) := Int.natCast_nonneg _
    have hc : (e : ℤ) * ((labelMembers (S n) (B n) e 0).card +
        3 * (labelMembers (S n) (B n) e v).card) ≤
        ((max (B n) (n - 3 * D.first r n) : ℕ) : ℤ) + 4 * e := by
      have hm : max 0 (((max (B n) (n - 3 * D.first r n) : ℕ) : ℤ) - (0 : ℕ) + e) ≤
          ((max (B n) (n - 3 * D.first r n) : ℕ) : ℤ) + e :=
        max_le (by positivity) (by simp)
      push_cast at hcount hm ⊢
      linarith only [hcount, hm]
    have hcR : (e : ℝ) * ((labelMembers (S n) (B n) e 0).card +
        3 * (labelMembers (S n) (B n) e v).card) ≤
        ((max (B n) (n - 3 * D.first r n) : ℕ) : ℝ) + 4 * e := by exact_mod_cast hc
    have hd := div_le_div_of_nonneg_right hcR hn'.le
    calc (e : ℝ) * (labelMembers (S n) (B n) e 0).card / n +
          3 * ((e : ℝ) * (labelMembers (S n) (B n) e v).card / n) =
          (e : ℝ) * ((labelMembers (S n) (B n) e 0).card +
            3 * (labelMembers (S n) (B n) e v).card) / n := by ring
      _ ≤ (((max (B n) (n - 3 * D.first r n) : ℕ) : ℝ) + 4 * e) / n := hd
      _ = _ := by ring
  · rw [add_zero]
    exact max_le le_rfl (max_le (by linarith only [hheight]) (by norm_num))

end Erdos361.Row3
