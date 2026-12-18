module

public import Erdos361.Exact.EighthRampData
public import Erdos361.UpperBound.Rows.Row22.Ceilings
import Erdos361.UpperBound.General.PrimeConductorCertificate
import Erdos361.UpperBound.Rows.Row19.Conductor
import Erdos361.UpperBound.Rows.T7.DenseZero
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Prime conductor ceilings on the ramp above three eighths

Keep the zero-class deficit in the conductor inequality. Equality at
order eleven needs zero deficit. At order thirteen the deficit must
reach the affine ceiling.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row22

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The rank bound with the actual deficit of the zero class. -/
private theorem eighth_ramp_prime (D : EighthRampData U S P a s)
    {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13)
    {C : ℝ} (hC : 0 ≤ C) (hc : C ≤ 1 - 2 * s) (ht : LabelTail U S p 0 C) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ C ∧ (p = 11 → 0 < w) ∧ ∃ J ≤ p - 1,
      (p : ℝ) * P s ≤ s - w + J * s - (1 - w) * (primeConductorRankBound p J : ℝ) := by
  have hl := D.hl
  have hp₀ := (Fact.out : p.Prime).pos
  let _ : NeZero p := ⟨hp₀.ne'⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  have hb₀ : b ≠ 0 := by
    rintro rfl
    linarith [one_le_of_labelTail_target D.hP hb ht]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) p
  let w := s - μ 0
  obtain ⟨⟨hw, hwC⟩, -, hword⟩ := primeConductor_wordCost sumsetGrowth D.hP hL hp₀
    (by linarith) hb hb₀ hC (by linarith) hc ht
  change w ≤ C at hwC
  have hden : 0 < 1 - w := by linarith
  have hwords : Row19.ConductorWords s (1 - w) b μ := by
    intro k r hr hpos hsum
    have h := hword k r hsum
    have hcost (i : Fin k) : primeConductorCost s w μ (r i) = (s - μ (r i)) / (1 - w) := by
      simp [primeConductorCost, hr i, hpos i]
    change 1 ≤ ∑ i, primeConductorCost s w μ (r i) at h
    simp_rw [hcost] at h
    rw [← Finset.sum_div, le_div_iff₀ hden, Finset.sum_sub_distrib] at h
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  have hpack (r : ZMod p) : μ r ≤ s :=
    (labelMass_le_width hp₀ D.hP (by linarith) hL r).trans (max_le (by linarith) (by linarith [D.ha]))
  obtain ⟨J, hJ, hmass⟩ := Row19.prime_mass_le hden (labelMass_nonneg hL) hpack hwords
    (primeConductorRankBound p) (fun _ hj => primeRankLower_certified hp hj)
  rw [sum_labelMass D.hP.toIsProfile hL, show μ 0 = s - w by dsimp [w]; ring] at hmass
  refine ⟨w, hw, hwC, ?_, J, hJ, hmass⟩
  rintro rfl
  exact sub_pos.mpr (D.h11 μ lam hL)

/-- A tail at order eleven would fill the zero class. -/
theorem eighth_ramp_eleven (D : EighthRampData U S P a s) :
    ¬ LabelTail U S 11 0 (1 - 2 * s) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro ht
  obtain ⟨w, -, hw, hpos, J, hJ, hmass⟩ :=
    eighth_ramp_prime D (Or.inl rfl) (by linarith [D.hu]) le_rfl ht
  have hpos := hpos rfl
  rw [D.hm] at hmass
  interval_cases J <;> norm_num [primeConductorRankBound] at hmass <;>
    linarith only [hmass, D.hl, D.hu, hpos, hw]

/-- At order thirteen every height strictly below the affine ceiling is excluded. -/
theorem eighth_ramp_thirteen (D : EighthRampData U S P a s) {C : ℝ}
    (hC : 0 ≤ C) (hc : C < ceilingThirteen s) : ¬ LabelTail U S 13 0 C := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  intro ht
  unfold ceilingThirteen at hc
  obtain ⟨w, hw₀, hw, -, J, hJ, hmass⟩ :=
    eighth_ramp_prime D (Or.inr rfl) hC (by linarith [D.hl]) ht
  rw [D.hm] at hmass
  interval_cases J <;> norm_num [primeConductorRankBound] at hmass <;>
    linarith only [hmass, D.hl, D.hu, hw₀, hw, hc]

/-- Approach the affine ceiling from below in the zero-label mass bound. -/
theorem eighth_ramp_dense (D : EighthRampData U S P a s)
    {μ lam : ZMod 13 → ℝ} (hL : LabelProfile U S s 13 μ lam) :
    μ 0 ≤ max (s - ceilingThirteen s / 2) (s / 2) := by
  have has : a ≤ s := by
    by_contra! h
    have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale s h.le
    linarith [D.hm, D.hl]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C := max 0 (ceilingThirteen s - ε)
  have hc : C < ceilingThirteen s :=
    max_lt (by unfold ceilingThirteen; linarith [D.hu]) (by linarith)
  have h := T7.labelMass_zero_le D.hP (by decide) (by linarith [D.hl]) has hL
    (eighth_ramp_thirteen D (le_max_left _ _) hc)
  exact h.trans (max_le
    (by linarith [show ceilingThirteen s - ε ≤ C from le_max_right _ _,
      le_max_left (s - ceilingThirteen s / 2) (s / 2)])
    (by linarith [D.ha, le_max_right (s - ceilingThirteen s / 2) (s / 2)]))

end Erdos361.Reciprocal
