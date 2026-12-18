module

public import Erdos361.UpperBound.Rows.Row6.O2LeftPhase
public import Erdos361.UpperBound.Rows.Row6.O2UpperRows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.Mid
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2K3Growth
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Profile rows for left saturated O2 certificates -/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared

/-- A slope bound controls the signed increment even when the two cutoffs are reversed. -/
theorem clipped_slope {P : ℝ → ℝ} {ρ L : ℝ} (hmono : Monotone P) (hslope : T7.SlopeUpTo P ρ L)
    (u v : ℝ) (hu : 0 ≤ u) (hvL : v ≤ L) :
    P v - P u ≤ max 0 (ρ * (v - u)) := by
  rcases le_or_gt u v with huv | huv
  · exact (hslope u v hu huv hvL).trans (le_max_right _ _)
  · exact (sub_nonpos.mpr (hmono huv.le)).trans (le_max_left _ _)

/-- A dense interval cannot end within a range with a lower slope bound. -/
theorem slope_excludes_dense {P : ℝ → ℝ} {ρ σ L D : ℝ} (hL : T7.SlopeUpTo P ρ L)
    (hD : T7.DenseBelow P σ D) (hρ : ρ ≤ σ) (hDL : D ≤ L) : False := by
  obtain ⟨u, v, hu, huv, hv, hmass⟩ := hD
  have hs := hL u v hu huv (hv.le.trans hDL)
  exact hmass.not_ge (hs.trans (mul_le_mul_of_nonneg_right hρ (sub_nonneg.mpr huv)))

/-- Profile inequalities shared by the step-one interval certificates. -/
structure O2IntervalRows (P : ℝ → ℝ) (a p w : ℝ) : Prop where
  monotone : Monotone P
  lip : ∀ u v : ℝ, u ≤ v → P v - P u ≤ v - u
  clipped : ∀ u v : ℝ, P v - P u ≤ max 0 (v - u)
  zero : ∀ t : ℝ, t ≤ a → P t = 0
  donor : ∀ t : ℝ, a + w ≤ t → t ≤ 37 / 84 - 3 * a → P t = p
  donorLower : ∀ t : ℝ, t ≤ a + w → -P t ≤ -(t - a - (w - p))
  growthTwo : P (2 * a) - P (2 * a + 2 * w) ≤ -(3 * p)
  pair : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2)
  denseThree : ∀ {L : ℝ} {k : ℕ}, T7.DenseBelow P (3 / 8) L → ∀ t : Fin k → ℝ,
    (∀ i, 0 ≤ t i) → ∑ i, t i ≤ 1 + a → 3 ≤ (∑ i, if L ≤ t i then 1 else 0) →
    ∑ i, windowMass P a (t i) ≤ a
  denseFour : ∀ {L : ℝ} {k : ℕ}, T7.DenseBelow P (5 / 18) L → ∀ t : Fin k → ℝ,
    (∀ i, 0 ≤ t i) → ∑ i, t i ≤ 1 + a → 4 ≤ (∑ i, if L ≤ t i then 1 else 0) →
    ∑ i, windowMass P a (t i) ≤ a
  pure : ∀ u v z : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ z → u + v + z ≤ 1 + a - w →
    windowMass P a u + windowMass P a v + windowMass P a z ≤ a
  repeated : ∀ (j : ℕ) (u v W : ℝ), j = 1 ∨ j = 2 → a ≤ u → u ≤ 1 → 0 ≤ v →
    j * u + (3 - j) * v ≤ 1 + a → (j = 2 → 2 * v ≤ 1 + a) → min a (u - a) ≤ W →
    (3 - j) * windowMass P a v + j * windowMass P a u ≤ a + max 0 (repeatedSlotCost a j u v W) / 8

/-- In the saturated branch, the profile is sparse below the purity height. -/
structure O2LeftRows (P : ℝ → ℝ) (a p w : ℝ) : Prop extends O2IntervalRows P a p w where
  purity : T7.SlopeUpTo P (1 / 8) (5 * a - 9 / 28)
  soft : P (37 / 84) - P (37 / 84 - 3 * a) ≤ a + (w - (4 * a - 9 / 28)) / 8

/-- The affine gates for a saturated left donor of parameter `k` with block `2k`
above the target. -/
structure O2LeftGates (k a p w : ℝ) : Prop where
  floor : 3 / 28 - a ≤ p + (w - (4 * a - 9 / 28)) / 8
  hinge : 4 * a - 9 / 28 ≤ w
  spanLo : k * p ≤ w
  spanHi : w ≤ (k + 1) * p
  width : w ≤ 37 / 84 - 4 * a
  block : 1 ≤ 2 * k * a + 2 * k * w - k * (k + 1) * p
  kr5 : w ≤ 19 / 28 - 13 * a / 2
  density : 15 / 32 - 7 * a / 2 ≤ 6 * p + w
  mass : (37 / 84 - 4 * a) / 8 ≤ p

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The profile and a filled block above the target supply the affine cell gates. -/
theorem o2_left_gates (D : O2Donor U S P a) (hd : D.d = 1) (hS : O2LeftSaturated D)
    (hexcess : 3 / 28 < P (37 / 84)) (hMass : (37 / 84 - 4 * a) / 8 ≤ P (37 / 84 - 3 * a))
    (hHinge : 1 + 4 * a - 3 * (37 / 84) < D.b - a)
    (hKR : D.b - a ≤ 19 / 28 - 13 * a / 2)
    (hblock : 1 ≤ D.toPrefixDonor.left (2 * D.k)) :
    O2LeftGates D.k a (P (37 / 84 - 3 * a)) (D.b - a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hKR, hS.density.le, hMass⟩
  · linarith only [hS.soft, hexcess]
  · linarith only [hHinge]
  · simpa only [hd, Nat.cast_one, one_mul] using D.span
  · simpa only [hd, Nat.cast_one, one_mul] using D.span_hi
  · linarith only [D.b_le]
  · have hd' : D.toPrefixDonor.d = 1 := hd
    simpa only [A10.PrefixDonor.left, Nat.cast_mul, Nat.cast_ofNat, hd', Nat.cast_one, mul_one] using hblock

/-- Construct the common interval inequalities from the actual step-one donor. -/
theorem o2_interval_rows (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (ha₁ : 1 / 25 ≤ a) (D : O2Donor U S P a) (hd : D.d = 1)
    (hp : 0 < P (37 / 84 - 3 * a)) (hw : 2 * P (37 / 84 - 3 * a) ≤ D.b - a)
    (hexcess : 3 / 28 < P (37 / 84)) : O2IntervalRows P a (P (37 / 84 - 3 * a)) (D.b - a) := by
  have ha : 0 < a := by linarith only [ha₁]
  have hx := leastPositive_actualPeriod hP ha
  have h420 := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  refine ⟨profile_monotone hP.toIsProfile, fun _ _ h => profile_sub_le hP.toIsProfile h,
    profile_sub_le_max hP.toIsProfile, ?_, ?_, ?_, ?_, pairTrim hP hclass hexcess ha₁, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale t ht
  · intro t hlo hhi
    have hbt : D.b ≤ t := by linarith only [hlo]
    exact le_antisymm (profile_monotone hP.toIsProfile hhi)
      (D.mass_eq.trans_le (profile_monotone hP.toIsProfile hbt))
  · intro t ht
    have hbt : t ≤ D.b := by linarith only [ht]
    have hlip := profile_sub_le hP.toIsProfile hbt
    linarith only [hlip, D.mass_eq]
  · have hg := o2_step_one_double_growth hP D hd hp hw
    rw [show 2 * D.b = 2 * a + 2 * (D.b - a) by ring] at hg
    linarith only [hg]
  · intro L k hD t ht hsum hr
    exact T7.denseWord_le hP h420 hx (Or.inl ⟨rfl, rfl⟩) hD t ht hsum hr
  · intro L k hD t ht hsum hr
    exact T7.denseWord_le hP h420 hx (Or.inr ⟨rfl, rfl⟩) hD t ht hsum hr
  · intro u v z hu hv hz hbudget
    have hb : a < D.b := by linarith only [hw, hp]
    have h := o2_trimmed_triple_at_donor hP h420 ha hb
      (by linarith only [ha, D.b_le]) (D.smallStep hP (by rw [hd]; norm_num)) hx hu hv hz
    have hheight : u + v + z - 1 - a ≤ u + v + z - 1 - 2 * a + D.b := by
      linarith only [hb]
    have hclip : u + v + z - 1 - 2 * a + D.b ≤ 0 := by linarith only [hbudget]
    rwa [max_eq_right hheight, max_eq_left hclip, add_zero] at h
  · intro j u v W hj hu hu' hv hsum hsum' hW
    exact o2_repeatedSlotTriple hP h420 hx hj hu hu' hv hsum hsum' hW

/-- Construct saturated left rows by adding purity and the soft bound to the interval rows. -/
theorem o2_left_rows (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (ha₁ : 4633 / 50000 ≤ a) (D : O2Donor U S P a) (hd : D.d = 1)
    (hp : 0 < P (37 / 84 - 3 * a)) (hw : 2 * P (37 / 84 - 3 * a) ≤ D.b - a)
    (hS : O2LeftSaturated D) (hexcess : 3 / 28 < P (37 / 84)) :
    O2LeftRows P a (P (37 / 84 - 3 * a)) (D.b - a) :=
  ⟨o2_interval_rows hP hclass (by linarith only [ha₁]) D hd hp hw hexcess, hS.slope,
    by linarith only [hS.soft]⟩

end Erdos361.Row6
