module

public import Erdos361.Exact.TwoBandSmallEightBound
public import Erdos361.UpperBound.Rows.Row2.Tripled
import all Erdos361.UpperBound.Rows.Row2.TripledEight
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Order-eight tripled bounds at equality with the anchor -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared A15

section

open Row20

/-- Even at equality the four-slot case obeys the finite pair bound. -/
theorem two_band_finite_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : a ≤ highStart) (hexA : benchmark ≤ P anchor) :
    ∀ᶠ n : ℕ in U, ∀ T V : ℕ, T ≤ V → V ≤ ⌊anchor * n⌋₊ →
      3 * (T + V) + 1 ≤ n + leastPositive (S n) →
      ActualTripledQuotient (S n) n (leastPositive (S n)) 8 T V →
      let X := (rowResidues (S n) (leastPositive (S n)) T).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 8)
      let Y := (rowResidues (S n) (leastPositive (S n)) V).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 8)
      X.card + Y.card = 4 →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) +
        (rowResidues (S n) (leastPositive (S n)) V).card ≤ (4 / 11 : ℝ) * leastPositive (S n) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let good (n T V : ℕ) : Prop :=
    T ≤ V ∧ V ≤ ⌊anchor * n⌋₊ ∧ 3 * (T + V) + 1 ≤ n + x n ∧
      ActualTripledQuotient (S n) n (x n) 8 T V ∧
      ((rowResidues (S n) (x n) T).image (ZMod.cast : ZMod (x n) → ZMod 8)).card +
        ((rowResidues (S n) (x n) V).image (ZMod.cast : ZMod (x n) → ZMod 8)).card = 4 ∧
      (4 / 11 : ℝ) * x n < ((rowResidues (S n) (x n) T).card : ℝ) + (rowResidues (S n) (x n) V).card
  by_contra hnot
  have hbad : ∀ᶠ n : ℕ in U, ∃ T V, good n T V := by
    filter_upwards [Ultrafilter.eventually_not.mpr hnot] with n hn
    change ¬ (∀ T V, _ → _ → _ → _ → _ → _) at hn
    push Not at hn
    simpa only [good, not_le] using hn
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
  obtain ⟨u, -, hu, hlim⟩ := boundedTendsto U (fun n => (V n : ℝ) / n) 0 anchor (by
    filter_upwards [hgood, hP.le_atTop (eventually_gt_atTop 0)] with n hn hpos
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos'.le, (div_le_iff₀ hpos').mpr ?_⟩
    exact (Nat.le_floor_iff (mul_nonneg (by norm_num [anchor]) hpos'.le)).mp hn.2.1)
  have hquot := hgood.mono fun _ h => h.2.2.2.1
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ := exists_fixed_tripled_labels hquot
  obtain ⟨n, hn, -, -, hXn, hYn⟩ := (hgood.and hlabels).exists
  have hr := hn.2.2.2.2.1
  rw [hXn, hYn] at hr
  let Q : ActualOrderEightPair U S u :=
    ⟨T, V, b, X, Y, hX, hY, hmiss, haper, by omega, hlim, hlabels,
      hgood.mono (fun _ h => ⟨h.1, h.2.2.1⟩), hgood.mono (fun _ h =>
        (mul_le_mul_of_nonneg_right (by norm_num : (179 / 500 : ℝ) ≤ 4 / 11) (Nat.cast_nonneg _)).trans_lt
          h.2.2.2.2.2)⟩
  exact hexA.not_gt (two_band_eight Q hP hclass ha (hu.trans (by norm_num [anchor, right])))

end

open Row2

/-- A strict violation of the fixed comparison supplies an actual
order-eight pair, whose mass falls short of the benchmark. -/
theorem two_band_fixed_eight (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a t u : ℝ)
    (e : ℕ) (T V : ℕ → ℕ) :
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    shortEnd ≤ a → a ≤ highStart → bound ≤ P cutoff →
    0 ≤ t → t ≤ u → u ≤ cutoff → 3 * (t + u) ≤ 1 + a →
    RemainingTripledOrder e →
    Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) →
    Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u) →
    Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)) →
    Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
      U (𝓝 (windowMass P a u)) →
    (∀ᶠ n in U, T n ≤ V n ∧ 3 * (T n + V n) + 1 ≤ n + leastPositive (S n) ∧
      ActualTripledQuotient (S n) n (leastPositive (S n)) e (T n) (V n) ∧
      SaturatedTripledRanks (S n) (leastPositive (S n)) e (T n) (V n)) →
    windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
  intro hP hS hal har hex _ _ huc _ he _ hV hzT hzV hcases
  rw [RemainingTripledOrder] at he
  subst he
  by_contra! hviol
  have ha₀ : 0 < a := (by norm_num [shortEnd] : (0 : ℝ) < shortEnd).trans_le hal
  have hx := minimumPeriod hP (hS.mono fun _ h => h.2) ha₀
  have hmass := (hzT.add hzV).sub (hx.tendsto.const_mul (179 / 500 : ℝ))
  have hfinite : ∀ᶠ n : ℕ in U, (179 / 500 : ℝ) * leastPositive (S n) <
      ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) +
        (rowResidues (S n) (leastPositive (S n)) (V n)).card := by
    filter_upwards [hmass.eventually (lt_mem_nhds (sub_pos.mpr hviol)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hgt hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hgt' := sub_pos.mp hgt
    rwa [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hn'] at hgt'
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ :=
    exists_fixed_tripled_labels (hcases.mono fun _ h => h.2.2.1)
  have hslot : 8 * 179 < 500 * (X.card + Y.card) := by
    obtain ⟨n, hn, hlab, hfin⟩ := (hS.and (hlabels.and hfinite)).exists
    exact slot_excess_of_finite (leastPositive_mem hn.2) hn.2 hlab.1 hlab.2.2.1 hlab.2.2.2 hfin
  let Q : Row20.ActualOrderEightPair U S u :=
    ⟨T, V, b, X, Y, hX, hY, hmiss, haper, hslot, hV, hlabels,
      hcases.mono fun _ h => ⟨h.1, h.2.1⟩, hfinite⟩
  have hclass : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    hS.mono fun _ h => ⟨(by norm_num : 420 ∣ 4620).trans h.1, h.2⟩
  have h := two_band_eight Q hP hclass (har.trans_eq (by norm_num [highStart, Row20.highStart]))
    (huc.trans (by norm_num [cutoff, Row20.right]))
  simp only [Row20.anchor, Row20.benchmark, cutoff, bound] at h hex
  linarith only [h, hex]

end Erdos361.Reciprocal
