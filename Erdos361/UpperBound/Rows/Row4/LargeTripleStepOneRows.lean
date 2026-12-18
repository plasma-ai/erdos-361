module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Z2
import Erdos361.UpperBound.Rows.Row4.LargeTripleClasses
import Erdos361.UpperBound.Rows.Row4.LargeTripleReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Filled intervals and reflected mass for the step-one donor boxes -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row4

open Shared

/-- A filled interval reflects across the target to forbid a window at step one. -/
theorem profile_le_of_unitBlock {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a A Z l u : ℝ} (hP : StandingProfile U S P a)
    (hfill : ∀ L R : ℝ, A < L → R < Z → ∀ᶠ n : ℕ in U, ∀ z : ℕ,
      L * n ≤ z → (z : ℝ) ≤ R * n → z ∈ S n)
    {k : ℕ} (hk : 0 < k) (hL : 1 - Z ≤ k * l) (hU : k * u ≤ 1 - A)
    (hu : k * u ≤ 1) : P u ≤ P l := by
  obtain ⟨Q, hQ, hsum⟩ := exists_classMass hP.toIsProfile (d := 1)
  have htotal (t : ℝ) : P t = Q 0 t := by
    rw [hsum, Finset.sum_eq_single 0]
    · exact fun q _ hq => (hq (Subsingleton.elim _ _)).elim
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [htotal u, htotal l]
  refine classMass_le_of_block (h := 0) hP (by decide : 0 < 1) (hQ 0) (ρ := 0) ?_
    (Eventually.of_forall fun _ => Subsingleton.elim _ _) hk hL hU hu
  intro L R hL hR
  exact (hfill L R hL hR).mono fun _ hn z _ => hn z

/-- At arities above the Lev parameter, the reflected deficit is affine in donor mass and span. -/
theorem profile_sub_le_of_stepOne_reflection_affine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a b c : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hp : 0 < P c) (hb : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hspan : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hev : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
      differenceStep (prefixMembers (S n) ⌊c * n⌋₊) (leastPositive (S n)) = 1 ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
      prefixMembers (S n) ⌊c * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    {j h : ℕ} (hj : j ≤ h) (hw : j * P c ≤ b - a) (hw' : b - a ≤ (j + 1) * P c)
    {l u : ℝ} (hl : 1 - h * b ≤ l) (hu : u ≤ 1 - h * a) :
    P u - P l ≤ j * (b - a) - ((j * (j + 1) / 2 : ℕ) : ℝ) * P c := by
  have hbound := profile_sub_le_of_stepOne_reflection hP hp hb hspan hev h hl hu
  have hdef := A2.deficit_eq (d := 1) (κ := j) (p := P c) (w := b - a) (by decide) hp.le
    (by simpa using hw) (by simpa using hw') h
  simp only [Nat.cast_one, div_one, one_mul, min_eq_right hj, Nat.mul_one] at hdef
  exact hbound.trans_eq hdef

end Erdos361.Row4
