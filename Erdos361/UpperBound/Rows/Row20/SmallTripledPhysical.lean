module

public import Erdos361.UpperBound.Rows.Row20.SmallTripledRanks
public import Erdos361.UpperBound.Rows.Row20.SmallMesh
public import Erdos361.UpperBound.Rows.Row20.Tiny

import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row20.SmallTripledEight
import Erdos361.UpperBound.Rows.Row20.SmallTripledEighteen
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Saturated inputs for the small-scale tripled pair -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row20

open A15 Shared

/-- The occupancy rate, in units of the period. -/
noncomputable def SmallTripledRate.value (rate : SmallTripledRate) : ℝ :=
  (rate.numerator : ℝ) / rate.denominator

/-- The remaining tiny or small estimate concerns actual rank-saturated quotients. -/
def SmallTripledCapsAt (rate : SmallTripledRate) (s lo hi : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    ramp s < P s → benchmark < P anchor → lo ≤ a → a ≤ hi →
    ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ t u : ℕ, t ≤ u → u ≤ ⌊anchor * n⌋₊ →
      3 * (t + u) + 1 ≤ n + leastPositive (S n) → ∀ e ∈ rate.orders, e ≠ 8 → e ≠ 18 →
        ActualTripledQuotient (S n) n (leastPositive (S n)) e t u →
        let X := (rowResidues (S n) (leastPositive (S n)) t).image
          (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
        let Y := (rowResidues (S n) (leastPositive (S n)) u).image
          (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
        (X + Y).card = (e + 1) / 3 → X.card + Y.card = (X + Y).card + 1 →
        ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
          ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) ≤
          (rate.value + η) * leastPositive (S n)

/-- The quotient cap bounds every finite budgeted window pair, including at zero scale. -/
theorem finiteSmallTripled_of_caps {rate : SmallTripledRate} {s lo hi : ℝ}
    (hcap : SmallTripledCapsAt rate s lo hi) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hex : ramp s < P s) (hexA : benchmark < P anchor) (hal : lo ≤ a) (har : a ≤ hi) (haU : a ≤ shortStart)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in U, ∀ t u : ℕ, t ≤ ⌊anchor * n⌋₊ → u ≤ ⌊anchor * n⌋₊ →
      3 * (t + u) + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) ≤
        (rate.value + η) * leastPositive (S n) := by
  filter_upwards [hcap U S P a hP hclass hex hexA hal har η hη, hclass, hP.omits,
    finiteSmallTripledEight hP hclass (haU.trans (by norm_num [shortStart, highStart])) hexA,
    finiteSmallTripledEighteen hP hclass haU hexA] with n hn hc hno h8 h18
  have hordered (t u : ℕ) (htu : t ≤ u) (hu : u ≤ ⌊anchor * n⌋₊)
      (hb : 3 * (t + u) + 1 ≤ n + leastPositive (S n)) :
      ((rowResidues (S n) (leastPositive (S n)) t).card : ℝ) +
        ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) ≤ (rate.value + η) * leastPositive (S n) := by
    by_contra! hv
    let y := leastPositive (S n)
    let k := (rowResidues (S n) y t).card + (rowResidues (S n) y u).card
    have hstrict : rate.numerator * y < rate.denominator * k := by
      have hnom := mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) y)
      change (rate.value + η) * y < ((rowResidues (S n) y t).card : ℝ) +
        (rowResidues (S n) y u).card at hv
      cases rate
      · have hh : (13 : ℝ) * y < 34 * k := by
          norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator] at hv
          dsimp [k]
          push_cast
          linarith only [hv, hnom]
        exact_mod_cast hh
      · have hh : (3 : ℝ) * y < 8 * k := by
          norm_num [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator] at hv
          dsimp [k]
          push_cast
          linarith only [hv, hnom]
        exact_mod_cast hh
    obtain ⟨e, he, hQ, hR, hK⟩ := exists_smallTripledQuotient rate hno hc.1
      (Row2.leastPositive_mem hc.2) hc.2 hb hstrict
    by_cases horder : e = 8
    · subst e
      have h := h8 t u htu hu hb hQ (hK.trans (congrArg (· + 1) hR))
      have hrate : (4 / 11 : ℝ) ≤ rate.value + η := by
        cases rate <;> norm_num [SmallTripledRate.value, SmallTripledRate.numerator,
          SmallTripledRate.denominator] <;> linarith only [hη]
      exact hv.not_ge (h.trans (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)))
    · by_cases horder₁₈ : e = 18
      · subst e
        have h := h18 t u hb hQ hR (hK.trans (congrArg (· + 1) hR))
        have hrate : (3 / 8 : ℝ) ≤ rate.value + η := by
          cases rate <;> norm_num [SmallTripledRate.value, SmallTripledRate.numerator,
            SmallTripledRate.denominator] <;> linarith only [hη]
        exact hv.not_ge (h.trans (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)))
      · exact hv.not_ge (hn t u htu hu hb e he horder horder₁₈ hQ hR hK)
  intro t u ht hu hb
  rcases le_total t u with h | h
  · exact hordered t u h hu hb
  · simpa only [add_comm] using hordered u t h ht (by simpa only [add_comm] using hb)

/-- The tiny window gate uses the remaining actual saturated orders. -/
theorem tinyTripledGateAt_of_caps {s : ℝ} (h : SmallTripledCapsAt .tiny s 0 (1 / 135)) : TinyTripledGateAt s := by
  intro U S P a hP hclass hex hexA hal har η hη
  simpa [SmallTripledRate.value, SmallTripledRate.numerator, SmallTripledRate.denominator] using
    finiteSmallTripled_of_caps h hP hclass hex hexA hal har (har.trans (by norm_num [shortStart])) hη

/-- The ordinary physical `3/8` mesh cap follows from the finite rank-saturated
casework and the limit of the inward-trimmed windows. -/
theorem smallMeshTripledAt_of_caps {s : ℝ} (h : SmallTripledCapsAt .small s (1 / 135) shortStart) :
    SmallMeshTripledAt s := by
  intro U S P a hP hclass hal har hex hexA t u ht htA hu huA hb
  have ha : 0 < a := by linarith only [hal]
  let x := fun n => leastPositive (S n)
  have hx := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let t' : Fin 6 → ℝ := ![t, u, t, u, t, u]
  have hne (i : Fin 6) : 0 ≤ t' i := by fin_cases i <;> first | exact ht | exact hu
  have hsum : ∑ i, t' i ≤ 1 + a := by simp [t', Fin.sum_univ_six]; linarith only [hb]
  obtain ⟨W, hW, -, hbud, hord, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 6 t'
    hP.toIsProfile hx hone (by linarith only [ha]) hne hsum
  have hlim (η : ℝ) (hη : 0 < η) : windowMass P a t + windowMass P a u ≤ (3 / 8 + η) * a := by
    have hcap := finiteSmallTripled_of_caps h hP hclass hex hexA hal har har hη
    apply le_of_tendsto_of_tendsto ((hmass 0).add (hmass 1)) (hx.tendsto.const_mul (3 / 8 + η))
    filter_upwards [hcap, hbud] with n hn hbn
    have heq (i j : Fin 6) (he : t' i = t' j) : W i n = W j n :=
      le_antisymm (hord i j he.le n) (hord j i he.ge n)
    rw [Fin.sum_univ_six] at hbn
    have hbn' : 3 * (W 0 n + W 1 n) + 1 ≤ n + leastPositive (S n) := by
      have h₂ := heq 2 0 rfl
      have h₃ := heq 3 1 rfl
      have h₄ := heq 4 0 rfl
      have h₅ := heq 5 1 rfl
      change W 0 n + W 1 n + W 2 n + W 3 n + W 4 n + W 5 n + 1 ≤
        n + leastPositive (S n) at hbn
      omega
    have ht' : W 0 n ≤ ⌊anchor * n⌋₊ := Nat.le_floor
      ((hW 0 n).trans (mul_le_mul_of_nonneg_right htA (Nat.cast_nonneg n)))
    have hu' : W 1 n ≤ ⌊anchor * n⌋₊ := Nat.le_floor
      ((hW 1 n).trans (mul_le_mul_of_nonneg_right huA (Nat.cast_nonneg n)))
    have hcmp := hn (W 0 n) (W 1 n) ht' hu' hbn'
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa [SmallTripledRate.value, SmallTripledRate.numerator,
      SmallTripledRate.denominator] using hcmp) (Nat.cast_nonneg n)
  by_contra! hbad
  let η := (windowMass P a t + windowMass P a u - 3 * a / 8) / (2 * a)
  have hη : 0 < η := div_pos (by linarith only [hbad]) (by positivity)
  have hEq : η * a = (windowMass P a t + windowMass P a u - 3 * a / 8) / 2 := by
    dsimp [η]
    field_simp [ha.ne']
  nlinarith only [hlim η hη, hEq, hbad]

end Erdos361.Row20
