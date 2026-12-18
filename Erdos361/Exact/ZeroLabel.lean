module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row17.ZeroClass
import Erdos361.UpperBound.Rows.T7.AdjacentPeriods
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-!
# Extending a full zero residue class

After dividing the multiples by their modulus, a full zero class
has density one. The period at that cutoff translates a full window
to every later endpoint.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem full_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {R : ℝ → ℝ} {y : ℕ → ℕ} {u v : ℝ}
    (hR : IsProfile U S R) (hy : IsActualPeriod U S y u) (hu : R u = u)
    (hv : 0 ≤ v) : R v = v := by
  have hmono := (Shared.windowMassBounds U S R y u hR hy).1
  obtain ⟨k, hk⟩ := exists_nat_gt (v / u)
  have hb := (div_lt_iff₀ hy.pos).mp hk
  clear hk
  induction k generalizing v with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hb
    linarith
  | succ k ih =>
    refine le_antisymm (Shared.profile_le_self hR hv) ?_
    rcases le_total v u with h | h
    · linarith [Shared.profile_sub_le hR h]
    · rw [Nat.cast_succ, add_mul, one_mul] at hb
      have hstep := hmono h
      rw [windowMass, windowMass, sub_self, Shared.profile_of_nonpos hR le_rfl,
        ih (sub_nonneg.mpr h) (by linarith)] at hstep
      linarith

/-- At zero minimum scale, full density of the multiples at one positive
cutoff implies their full density at every nonnegative cutoff. -/
theorem zero_label_full {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s t : ℝ} {e : ℕ} (hP : StandingProfile U S P 0)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (he : 0 < e) (hs : 0 < s)
    (hm : Tendsto (fun n : ℕ => (e : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ e 0).card / n) U (𝓝 s))
    (ht : 0 ≤ t) : ∃ μ lam : ZMod e → ℝ, LabelProfile U S t e μ lam ∧ μ 0 = t := by
  have : NeZero e := ⟨he.ne'⟩
  have he' : 0 < (e : ℝ) := Nat.cast_pos.mpr he
  let Q := fun n => (S n).comap (Row17.scaleHom e)
  obtain ⟨R, hR⟩ := Shared.exists_isProfile U hP.le_atTop Q
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs.le e
  have hfull : R (s / e) = s / e := by
    have heq := tendsto_nhds_unique (hL.mass 0) hm
    rw [Row17.scaledZero_profile he hL hR] at heq
    rwa [eq_div_iff he'.ne', mul_comm]
  obtain ⟨y, _, Y, _, hy, _, h₁, h₂, h₃, h₄⟩ :=
    T7.exists_adjacentPeriods hP hx le_rfl le_rfl (div_pos hs he')
  have hY : Y = s / e := by linarith
  subst Y
  have hperiod : IsActualPeriod U Q y (s / e) := by
    refine ⟨hy.mem.mono fun n hn => ?_, hy.tendsto, hy.pos⟩
    exact (S n).nsmul_mem hn e
  obtain ⟨ν, κ, hK⟩ := exists_labelProfile U (S := S) ht e
  refine ⟨ν, κ, hK, ?_⟩
  rw [Row17.scaledZero_profile he hK hR, full_windows hR hperiod hfull (div_nonneg ht he'.le),
    mul_div_cancel₀ _ he'.ne']

end Erdos361.Reciprocal
