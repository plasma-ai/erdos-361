module

public import Erdos361.UpperBound.Rows.Row20.SmallTripledTailBridge

import Erdos361.UpperBound.Rows.Row2.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite small-scale tripled comparisons from a core comparison

A fixed violation of a rate at one saturated order gives fixed labels along the ultrafilter.
Finite excess in units of the period then gives full tails at the heights `k*(1+c)/3` of
every power of their core, including at zero limiting scale. A core comparison that
excludes such tails proves the rate.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20

open A15 Shared

/-- A rate holds at one saturated order whenever no core of that order has full tails at
the heights `k*(1+c)/3`, for minimum scales up to `c`. -/
theorem finiteSmallTripled_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c θ : ℝ} {e : ℕ} (he : 0 < e) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (ha : a ≤ c)
    (hrank : (((e + 1) / 3 : ℕ) : ℝ) ≤ θ * e)
    (hcore : ∀ {C : Finset (ZMod e)} {b : ZMod e}, C.card = (e + 1) / 3 → 0 ∈ C →
      b ∉ C + C + C → Aperiodic (C + C + C) →
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ e ∣ leastPositive (S n)) →
      (∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
        ProfileTail U S (1 : ZMod e) r (k * ((1 + c) / 3))) → False) :
    ∀ᶠ n : ℕ in U, ∀ T V : ℕ, 3 * (T + V) + 1 ≤ n + leastPositive (S n) →
      ActualTripledQuotient (S n) n (leastPositive (S n)) e T V →
      let X := (rowResidues (S n) (leastPositive (S n)) T).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
      let Y := (rowResidues (S n) (leastPositive (S n)) V).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
      (X + Y).card = (e + 1) / 3 → X.card + Y.card = (X + Y).card + 1 →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) +
        (rowResidues (S n) (leastPositive (S n)) V).card ≤ θ * leastPositive (S n) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let X' (n T : ℕ) := (rowResidues (S n) (x n) T).image (ZMod.cast : ZMod (x n) → ZMod e)
  let good (n T V : ℕ) : Prop :=
    3 * (T + V) + 1 ≤ n + x n ∧ ActualTripledQuotient (S n) n (x n) e T V ∧
    (X' n T + X' n V).card = (e + 1) / 3 ∧
    (X' n T).card + (X' n V).card = (X' n T + X' n V).card + 1 ∧
    θ * x n < ((rowResidues (S n) (x n) T).card : ℝ) + (rowResidues (S n) (x n) V).card
  by_contra hnot
  have hbad : ∀ᶠ n : ℕ in U, ∃ T V, good n T V := by
    filter_upwards [Ultrafilter.eventually_not.mpr hnot] with n hn
    change ¬ (∀ T V, _ → _ → _ → _ → _) at hn
    push Not at hn
    simpa only [good, X', x, not_le] using hn
  let T (n : ℕ) := if h : ∃ T V, good n T V then h.choose else 0
  have hT : ∀ᶠ n : ℕ in U, ∃ V, good n (T n) V := by
    filter_upwards [hbad] with n hn
    rw [show T n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  let V (n : ℕ) := if h : ∃ V, good n (T n) V then h.choose else 0
  have hgood : ∀ᶠ n : ℕ in U, good n (T n) (V n) := by
    filter_upwards [hT] with n hn
    rw [show V n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ :=
    exists_fixed_tripled_labels (hgood.mono fun _ hh => hh.2.1)
  obtain ⟨n, hn, -, -, hXn, hYn⟩ := (hgood.and hlabels).exists
  have hc := hn.2.2.1
  have hr := hn.2.2.2.1
  change (X' n (T n) + X' n (V n)).card = (e + 1) / 3 at hc
  change (X' n (T n)).card + (X' n (V n)).card = (X' n (T n) + X' n (V n)).card + 1 at hr
  change X' n (T n) = X at hXn
  change X' n (V n) = Y at hYn
  rw [hXn, hYn] at hc hr
  have hQ : ∀ᶠ n : ℕ in U, x n ∈ S n ∧ 0 < x n ∧ e ∣ x n ∧
      X' n (T n) = X ∧ X' n (V n) = Y :=
    (hclass.and hlabels).mono fun _ hh =>
      ⟨Row2.leastPositive_mem hh.1.2, hh.1.2, hh.2.1, hh.2.2.2⟩
  have hrank' : (X.card : ℝ) + Y.card - 1 ≤ θ * e := by
    have h : (X.card : ℝ) + Y.card = (((e + 1) / 3 : ℕ) : ℝ) + 1 := by
      rw [← hc]
      exact_mod_cast hr
    linarith only [h, hrank]
  have htail {k : ℕ} (hk : 0 < k) {r : ZMod e} (hr' : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
      ProfileTail U S (1 : ZMod e) r (k * ((1 + c) / 3)) :=
    repeated_core_profile_tails_of_finite_excess he hP.le_atTop hP.scale (by linarith only [ha]) hQ
      (hgood.mono fun _ hh => hh.1) hrank' (hgood.mono fun _ hh => hh.2.2.2.2) hk hr'
  have hz : (0 : ZMod e) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
  exact hcore hc hz hmiss haper (hlabels.mono fun _ hh => ⟨hh.2.1, hh.1⟩) fun _ hk _ hr' => htail hk hr'

end Erdos361.Row20
