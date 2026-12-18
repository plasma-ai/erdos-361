module

public import Erdos361.Exact.ElevenProfileDefs
public import Erdos361.UpperBound.Rows.Row20.SmallTripledEleven
import all Erdos361.UpperBound.Rows.Row20.SmallTripledEleven
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.LabelWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The order-eleven cores at equality

For the second core, retain the actual mass of class zero. The other
three classes together have scaled mass at most 3/10. Equality at the
cutoff therefore forces all but a vanishing fraction of the multiples.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Row20 A15 Shared

private theorem second_core_full {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (haU : a < 1 / 30)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (hm : 3 / 55 ≤ P (3 / 10))
    {b : ZMod 11} (hb : b ≠ 0) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b)
    (hperiod : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod 11) = 0)
    (htail : ∀ᶠ n : ℕ in U, ShortElevenTails (S n) n (secondElevenCore b)) :
    ElevenFull U S 11 := by
  let T (n : ℕ) := ⌊(3 / 10 : ℝ) * n⌋₊
  let L (n : ℕ) := ⌊(1 / 10 : ℝ) * n⌋₊
  have hs : (0 : ℝ) ≤ 3 / 10 := by norm_num
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (3 / 10)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 (1 / 10)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  obtain ⟨μ₀, h₀⟩ := exists_label_mass_at (U := U) (S := S) hs (0 : ZMod 11)
  obtain ⟨μ₈, h₈⟩ := exists_label_mass_at (U := U) (S := S) hs (8 * b)
  obtain ⟨μ₉, h₉⟩ := exists_label_mass_at (U := U) (S := S) hs (9 * b)
  obtain ⟨μ₁₀, h₁₀⟩ := exists_label_mass_at (U := U) (S := S) hs (10 * b)
  have hcov : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ T n → z ∈ S n →
      (z : ZMod 11) ∈ secondElevenCore b := by
    filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz0 hzT hzS
    exact core_covers_prefix_at hs le_rfl hom ht
      (by rw [hbn]; exact fun r => (orderElevenCore_complement b r hb).2)
      (mem_labelMembers.mpr ⟨⟨hz0, hzT⟩, hzS, rfl⟩)
  have hzcap := packedLabelMass_at hs hP.le_atTop
    (f := fun _ => 0) (L := 0) (by simp) h₀ (by simp)
  have hfloors := secondCoreWords b
  have hcap9 := T6.labelWidth_le_radius (by decide : 0 < 11) (by decide : 2 ≤ 5) (9 * b)
    (X := fun n => labelMembers (S n) (T n) 11 (9 * b))
    (ρ := 3 / 10 - 1 / 5) (by norm_num) (θ := fun _ => 0) hP.le_atTop hP.omits
    (hn.mono fun _ h => by rw [h]; exact hfloors.2.2.2.1) (by
      filter_upwards [hP.omits, hn, htail] with n hom hbn ht z hz
      obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      have hhi : (z : ℝ) ≤ 3 / 10 * n :=
        (show (z : ℝ) ≤ T n by exact_mod_cast hzT).trans (Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n)))
      have hlo := core_complement_floor (k := 4) hom ht hzS (by rw [hbn, hzr]; exact hfloors.2.1)
      have hlo' : (13 : ℝ) * n ≤ 20 * (4 * z) := by exact_mod_cast hlo
      refine ⟨hzS, hzr, ?_, ?_⟩ <;> norm_num <;> linarith [Nat.cast_nonneg (α := ℝ) n])
    (by simp) h₉
  have hp := hP.scale.eventually (Iio_mem_nhds haU)
  have hε := (tendsto_const_div_atTop_nhds_zero_nat (26 : ℝ)).mono_left hP.le_atTop
  have hcap := le_of_tendsto_of_tendsto ((h₈.add h₁₀).const_mul 11) ((hT.sub hL).add hε) (by
    filter_upwards [hP.omits, hP.le_atTop (eventually_ge_atTop 10000), hn, hp, hperiod, htail, hmin]
      with n hom hn0 hbn hp' hpr ht hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpU : (leastPositive (S n) : ℝ) ≤ n / 30 := by
      have h := (div_lt_iff₀ hn').mp (Set.mem_Iio.mp hp')
      linarith
    have hrecv := secondEleven_receivers_at (c := 3 / 10) (by norm_num [left]) le_rfl
      hom hn0 hbn hpos (Row2.leastPositive_mem hpos) hpr hpU ht
    have hcast : (11 : ℝ) * (((labelMembers (S n) (T n) 11 (8 * b)).card : ℝ) +
        (labelMembers (S n) (T n) 11 (10 * b)).card) ≤ (T n : ℝ) - L n + 26 := by
      exact_mod_cast hrecv
    simpa only [mul_div_assoc, add_div, sub_div] using div_le_div_of_nonneg_right hcast hn'.le)
  have htotal := labelMass_sum_at hP h₀ h₈ h₉ h₁₀ hcov
  norm_num at hzcap hcap9 hcap
  have heq : 11 * μ₀ = 3 / 10 := by linarith
  unfold ElevenFull
  simpa only [Nat.cast_ofNat, mul_div_assoc, heq] using h₀.const_mul 11

/-- An extremal profile with positive loss in the multiples of eleven
cannot have either of the short order-eleven cores. -/
theorem eleven_profile_small_core_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a) (haU : a < 1 / 30)
    (hc : c < 1 / 40) (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) (hloss : ¬ElevenFull U S 11) (hexA : benchmark < P anchor)
    {D : Finset (ZMod 11)} {b : ZMod 11} (hcard : D.card = 4) (hzero : 0 ∈ D) (hmiss : b ∉ D + D + D)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 11) = b ∧ 11 ∣ leastPositive (S n))
    (htails : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => D),
      ProfileTail U S (1 : ZMod 11) r (k * ((1 + c) / 3))) : False := by
  have hb₀ : b ≠ 0 := by
    rintro rfl
    have hpair : (0 : ZMod 11) ∈ D + D := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, hpair, 0, hzero, zero_add _⟩)
  have hfull := elevenTails_of_profile hc htails
  have hn := hb.mono fun _ h => h.1
  rcases orderElevenCore_shape D hb₀ hzero hcard hmiss with hD | hD
  · rw [hD] at hfull
    exact hexA.not_ge (firstEleven_profile_le hP hb₀ hn hfull)
  · rw [hD] at hfull
    have hperiod := hb.mono fun _ h => (ZMod.natCast_eq_zero_iff _ _).mpr h.2
    exact hloss (second_core_full hP haU hmin hm hb₀ hn hperiod hfull)

end Erdos361.Reciprocal
