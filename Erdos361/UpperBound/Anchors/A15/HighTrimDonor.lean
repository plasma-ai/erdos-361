module

public import Erdos361.UpperBound.Anchors.A15.HighTrim
public import Erdos361.UpperBound.Anchors.A15.DonorGeometry

import Erdos361.Certificates.T6HighShell.TrimCover
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Closing the shifted high strip by translated donor elimination -/

@[expose] public section

open Filter Topology

namespace Erdos361.A15

open Erdos361.Certificates.T6HighShell Shared Row20

/-- The last of the five high pieces follows from the doubled and pure-six
caps and 92 checked affine donor comparisons. -/
theorem high_trim_bound (hdouble : DoubledGate) (hsix : HighPureSixGate) :
    ScaledPrefixBound 420 anchor benchmark (1223 / 20020) exteriorStart := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha₀ ha₁ hex
  let t : ℝ := 1 / 2 - anchor - 3 * a / 2
  let p : ℝ := P t
  have hpFloor : benchmark - (anchor - 1 / 4) + 3 * a / 44 < p := by
    linarith only [high_trim_shell hdouble hsix hP hS ha₀ ha₁ hex, hex]
  have hp : 0 < p := by norm_num [benchmark, anchor] at hpFloor; linarith
  have ht : 0 ≤ t := by norm_num [t, anchor, exteriorStart] at ha₁ ⊢; linarith
  have hT : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le ht))
  obtain ⟨D, -⟩ := exists_donorGeometry hP hT hp (hS.mono fun _ hn => hn.2)
  let d := D.step
  let k := D.parameter
  let b : ℝ := a + D.span
  have hd : 0 < d := D.positive.1
  have hk : 0 < k := D.positive.2
  have hdk : d * k ≤ 5 := by
    by_contra! h
    have hprod : (6 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    have h₀ := mul_le_mul_of_nonneg_right hprod hp.le
    have h₁ := D.packing.1
    have h₂ := D.packing.2.2
    change (d : ℝ) * k * p ≤ D.span at h₁
    norm_num [t, anchor, benchmark] at h₂ hpFloor
    linarith only [h₀, h₁, h₂, hpFloor, ha₀]
  have hd₅ : d ≤ 5 := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk₅ : k ≤ 5 := (Nat.le_mul_of_pos_left k hd).trans hdk
  have hd420 : d ∣ 420 := by interval_cases d <;> decide
  let q : Fin 3 → ℝ := ![b, a, p]
  have hbase : ∀ r ∈ trimBase d k, r.Holds q := by
    intro r hr
    simp only [trimBase, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Bound.Holds, Fin.sum_univ_three, q, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    · exact ha₁
    · linarith only [ha₀]
    · have h := D.packing.2.2
      norm_num [t, anchor] at h ⊢
      dsimp [b]
      linarith only [h]
    · dsimp [b]
      linarith only [D.packing.1]
    · dsimp [b]
      linarith only [D.packing.2.1]
    · norm_num [anchor, benchmark] at hpFloor
      linarith only [hpFloor]
  have hcompat (m : ℕ) : ∀ᶠ n : ℕ in U,
      (n : ZMod d) = ((firstArity d k + m * d : ℕ) : ZMod d) * D.residue := by
    filter_upwards [hS] with n hn
    have hzero := (ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn.1)
    simp [hzero, firstArity]
  have ha : 0 < a := by linarith
  have hleft {h : ℕ} (hh : 1 ≤ (h : ℝ) * a + 2 * k * D.span -
      (k : ℝ) * (k + 1) * d * p) : (leftRow d k h).Holds q := by
    norm_num [leftRow, Bound.Holds, Fin.sum_univ_three, q, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    dsimp [b]
    nlinarith only [hh]
  have hright {h : ℕ} (hh : (h : ℝ) * a + ((h : ℝ) - 2 * k) * D.span +
      (k : ℝ) * (k + 1) * d * p ≤ 1) : (rightRow d k h).Holds q := by
    norm_num [rightRow, Bound.Holds, Fin.sum_univ_three, q, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    dsimp [b]
    nlinarith only [hh]
  rcases D.bracket ha hp.le (firstArity_ge hd hd₅ hk₅) hd hcompat with hfirst | ⟨m, hm, hlow, hhigh⟩
  · apply infeasible_sound (trim_first hd hk hdk) q
    simpa only [List.mem_cons] using fun r hr => hr.elim (fun e => e ▸ hleft hfirst) (hbase r)
  · let h := firstArity d k + m * d
    have hh : h ≤ 16 := by
      by_contra! hbad
      have h17 : (17 : ℝ) ≤ h := by exact_mod_cast hbad
      have hbound : (h : ℝ) * a ≤ 1 := by exact_mod_cast hm
      linarith only [mul_le_mul_of_nonneg_right h17 ha.le, hbound, ha₀]
    have hge : firstArity d k ≤ h := Nat.le_add_right _ _
    have hdiv : d ∣ h := Nat.dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)
    have hlow' := hright (h := h) (by exact_mod_cast hlow)
    have hhigh' := hleft (h := h + d) (by
      push_cast
      have hh : (firstArity d k : ℝ) + ((m : ℝ) + 1) * d = (h : ℝ) + d := by
        dsimp [h]; push_cast; ring
      rwa [hh] at hhigh)
    apply infeasible_sound (trim_seam hd hk hdk hge hh hdiv) q
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hlow'
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hhigh'
    exact hbase r hr

/-- The scale range of the first four high pieces. -/
def HighInnerBound : Prop := ScaledPrefixBound 420 anchor benchmark highStart (1223 / 20020)

/-- The inner high comparisons and the two projected caps cover all five high pieces. -/
theorem highScaleBound_of_inner (hinner : HighInnerBound) (hdouble : DoubledGate)
    (hsix : HighPureSixGate) : HighScaleBound := by
  change ScaledPrefixBound 420 anchor benchmark highStart exteriorStart
  apply ScaledPrefixBound.of_cover
  intro a ha₀ ha₁
  by_cases h : a ≤ 1223 / 20020
  · exact ⟨_, _, ha₀, h, hinner⟩
  · exact ⟨_, _, le_of_not_ge h, ha₁, high_trim_bound hdouble hsix⟩

end Erdos361.A15
