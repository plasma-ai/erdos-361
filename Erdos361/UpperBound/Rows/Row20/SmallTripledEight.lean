module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledEight

import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The finite small-scale order-eight case, including zero limiting scale -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open Shared A15

/-- Anchor excess rules out any frequent finite order-eight violation of
the `4/11` pair comparison in the four-slot case. -/
theorem finiteSmallTripledEight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : a ≤ highStart) (hex : benchmark < P anchor) :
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
  exact hex.not_ge (Q.profile_le hP hclass ha (hu.trans (by norm_num [anchor, right])))

end Erdos361.Row20
