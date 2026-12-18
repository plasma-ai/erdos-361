module

public import Erdos361.Exact.RampShape
import Erdos361.Exact.RampShapeModel
import Erdos361.Exact.RampShapeShift
import Erdos361.Exact.RampMoreDouble
import Erdos361.Exact.RampMoreShort
import Erdos361.Exact.RampMorePositive
import Erdos361.Exact.RampMoreFour
import Erdos361.Exact.RigidZero
import Erdos361.Exact.RigidTwo
import Erdos361.Exact.RigidPositiveTrim
import Erdos361.UpperBound.Shared.Hits
import Mathlib.Tactic.Linarith

/-!
# Rigidity from the order-five upper bound on multiples of six

The upper bound at the reflected cutoff forces an extremal doubling
rate. This excludes a positive minimum. Translating a single interval
then proves equality at one third, where rigidity determines the model.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

theorem ramp_more_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hdiv : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n)
    (hc : 1 / 3 < c) (hc' : c ≤ 3 / 8) (hm : (2 * c - 1 / 4) / 5 ≤ P c) :
    a = 0 := by
  have hp := Shared.pairCountLimit U S P hP.toIsProfile hP.omits (1 - 2 * c) (2 * c)
    (by linarith) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hp
  have hs := ramp_more_short hP hdiv hc hc' hm
  have hu : P (2 * c) ≤ 3 * P c := by linarith
  have heq := le_antisymm (ramp_more_cap hP hdiv hc.le (by linarith)) hm
  refine le_antisymm (le_of_not_gt fun h => ?_) ha
  obtain ⟨T, b, hT, _, htrim⟩ := positive_trim hP h (by linarith : 0 < c)
    (by linarith : 0 < P c)
  obtain ⟨hgcd, hdbl⟩ := ramp_more_double hT hdiv hc hc' hm hu
  exact ramp_more_no_positive_trim hT hc hc' heq htrim hgcd
    (ramp_more_span hT hdiv hc hc' hm) hdbl

theorem ramp_more_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hx : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n))
    (hdiv : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n)
    (hc : 1 / 3 < c) (hc' : c ≤ 3 / 8) (hm : (2 * c - 1 / 4) / 5 ≤ P c) :
    P c = (2 * c - 1 / 4) / 5 ∧
    Tendsto (fun n => (((multiplesInInterval (n / 3) 5 ∪
      ((Finset.Ioc (n / 4) (n / 3)).filter fun x => 5 ∣ x + n)) \
      ((Finset.Icc 1 (n / 3)).filter (· ∈ S n))).card : ℝ) / n) U (𝓝 0) := by
  have heq := le_antisymm (ramp_more_cap hP hdiv hc.le (by linarith)) hm
  refine ⟨heq, ?_⟩
  have ha0 := ramp_more_zero hP ha hdiv hc hc' hm
  subst a
  have hmass : 1 / 12 ≤ P (1 / 3) := by
    have h := ramp_shift (x := 1 / 3) (y := c) (z := c - 1 / 3) hP hx
      (by norm_num) hc.le (by linarith)
    rw [show 1 / 3 + (c - 1 / 3) = c by linarith] at h
    have hcap := ramp_more_cap (y := c + (c - 1 / 3)) hP hdiv (by linarith) (by linarith)
    linarith
  obtain ⟨hgcd, hpure⟩ := ramp_more_four hP hdiv hmass hc hc' (by linarith)
  have hq : ∀ᶠ n in (U : Filter ℕ), 3 < leastNondivisor n := by
    filter_upwards [hdiv, hP.le_atTop (eventually_gt_atTop 0)] with n hd hn
    by_contra! h
    have hlo := two_le_leastNondivisor n
    apply leastNondivisor_not_dvd hn
    rcases (show leastNondivisor n = 2 ∨ leastNondivisor n = 3 by omega) with h2 | h3
    · rw [h2]
      omega
    · rw [h3]
      omega
  have hmass' : 1 / ((3 : ℕ) * ((3 : ℝ) + 1)) ≤ P (1 / ((3 : ℕ) : ℝ)) := by
    norm_num
    exact hmass
  have htwo := zero_rigidity (by decide : 2 ≤ 3) hP (hq.and hx) hmass'
  have hout := ((rigid_two (by decide : 2 ≤ 3) hP hmass' (hq.and hx) htwo hgcd).resolve_left hpure).2.2
  have hup := ramp_more_cap (y := 1 / 3) hP hdiv le_rfl (by norm_num)
  have hlim := Shared.profileAlongCutoffs U S P hP.toIsProfile (fun n => n / 3) (1 / 3)
    (by
      apply tendsto_const_nhds.congr'
      filter_upwards [hdiv, hP.le_atTop (eventually_gt_atTop 0)] with n hd hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h : 3 * ((n / 3 : ℕ) : ℝ) = n := by
        exact_mod_cast (show 3 * (n / 3) = n by omega)
      exact (eq_div_iff hn'.ne').mpr (by linarith))
  rw [show P (1 / 3) = 1 / 12 by linarith] at hlim
  have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  have hright := (hout.add (hone.add_const (1 / 12))).sub hlim
  rw [zero_add, zero_add, sub_self] at hright
  apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) _ hright
  filter_upwards [hdiv, hP.le_atTop (eventually_gt_atTop 0)] with n hd hn
  let D := multiplesInInterval (n / 3) 5 ∪
    ((Finset.Ioc (n / 4) (n / 3)).filter fun x => 5 ∣ x + n)
  let C := (Finset.Icc 1 (n / 3)).filter (· ∈ S n)
  have hD : 12 * D.card ≤ n + 12 := by
    have h : D.card ≤ _ := ramp_model_card (n / 3) n
    omega
  have hcount : (D \ C).card + C.card = (C \ D).card + D.card := by
    rw [Finset.card_sdiff_add_card, Finset.card_sdiff_add_card, Finset.union_comm]
  change ((D \ C).card : ℝ) / n ≤ ((C \ D).card : ℝ) / n + (1 / n + 1 / 12) - (C.card : ℝ) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_sub_iff_add_le, ← add_div, ← Nat.cast_add, hcount, Nat.cast_add, add_div]
  apply add_le_add le_rfl
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith only [show 12 * (D.card : ℝ) ≤ n + 12 by exact_mod_cast hD]

end Erdos361.Reciprocal
