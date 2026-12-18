module

public import Erdos361.Exact.ThirdPlateauExact
import Erdos361.Exact.ThirdPlateauConductor
import Erdos361.Exact.ThirdPlateauData
import Erdos361.Exact.ThirdPlateauEquality
import Erdos361.Exact.ThirdPlateauLarge
import Erdos361.Exact.ThirdPlateauMid
import Erdos361.Exact.ThirdPlateauRank
import Erdos361.Exact.ThirdPlateauReverse
import Erdos361.Exact.ZeroAffine
import Erdos361.UpperBound.Rows.Row17.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Classification of equality on the plateau above one third -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- At zero minimum scale the constant upper bound to the right
of equality would force positive mass even at zero. -/
private theorem third_plateau_data {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 1 / 3 < s) (hu : s < 13 / 36) (ha : 0 ≤ a) (hm : P s = 1 / 12) :
    ThirdPlateauData U S P a s := by
  have hle : a ≤ 13 / 36 := by
    by_contra! h
    linarith [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale s (hu.trans h).le]
  have hb : P (13 / 36) = 1 / 12 := by
    have hcap := (Row17.scaled_all (s := 13 / 36) le_rfl (by norm_num)).profile_le hP hS ha hle
    linarith [Shared.profile_monotone hP.toIsProfile hu.le]
  refine ⟨hP, hS, hl, hu, ?_, hm, hb⟩
  rcases ha.eq_or_lt with rfl | h
  · have h := zero_affine_left (q := 0) (r := 1 / 12) hP (hS.mono fun _ hn => hn.2) hu
      (fun _ _ hv => by linarith [Shared.profile_monotone hP.toIsProfile hv])
      (by linarith) (le_refl 0) (by linarith)
    linarith [Shared.profile_of_nonpos hP.toIsProfile (le_refl 0)]
  exact h

/-- A competitive prefix fills the interval from one quarter to
one third. Only the large minimum case can attain equality. -/
theorem third_plateau_profile {s : ℝ} (hl : 1 / 3 < s) (hu : s < 13 / 36) :
    ThirdPlateauProfile s := by
  intro U S P a hP hS ha hm
  have D := third_plateau_data hP hS hl hu ha hm
  rcases lt_or_ge a (1 / 9) with h | h
  · have hp := third_plateau_reverse hP D.ha h D.hb.ge (third_plateau_cap D)
    exact (third_plateau_pair D hp).elim
  rcases le_or_gt a (1 / 8) with h' | h'
  · obtain ⟨rfl, he⟩ := third_plateau_mid hP hS hl hu hm h h'
    exact (third_plateau_equality D he).elim
  exact third_plateau_large hP hS hl hu.le h' hm

/-- Exact counts at moving cutoffs throughout the open plateau. -/
theorem third_plateau_moving {s : ℝ} {M : ℕ → ℕ} (hl : 1 / 3 < s) (hu : s < 13 / 36)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n →
      intervalMaximumSize (M n) n = n / 12 + 3 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + n / 12 + 2 :=
  third_plateau_exact hl hu (third_plateau_profile hl hu) hM

/-- The two fixed floor cutoffs on multiples of sixty. -/
theorem third_plateau_counts {s : ℝ} (hl : 1 / 3 < s) (hu : s < 13 / 36) :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n →
      maximumSizeReal s n = n / 12 + 3 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + n / 12 + 2 :=
  third_plateau_real hl hu (third_plateau_profile hl hu)

theorem square_root_third_plateau_counts {s : ℝ} (hl : 1 / 3 < s) (hu : s < 13 / 36) :
    SquareRootBound s (fun n => 60 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 60 ∣ n) :=
  square_root_third_plateau hl hu (third_plateau_profile hl hu)

end Erdos361.Reciprocal
