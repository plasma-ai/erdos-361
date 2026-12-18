module

public import Erdos361.UpperBound.Rows.Row16.FloorTrimWindows
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T2.ActualHalfPair
import Mathlib.Tactic.Linarith

/-!
# Opposite windows across the order-seven interval

At any minimum scale up to 17/200, the retained-prefix inequality forces
a pair of windows above half their period. The saturated quotient from
this pair has a prescribed tail height even at minimum scale zero.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row16

/-- If every retained prefix is deficient, a saturated pair must exist. -/
theorem seven_range_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hl : 8 / 27 ≤ s) (hu : s ≤ 256 / 825) (hm : (2 * s - 1 / 6) / 7 ≤ P s)
    (ha : a ≤ 17 / 200) (hr : ∀ A : ℝ, 1 - 3 * s ≤ A → A ≤ 1 - 3 * s + 17 / 200 →
      P A + (s - A) / 4 < (2 * s - 1 / 6) / 7) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), 7 ≤ e ∧ Odd e ∧ ¬ e ∣ 60 ∧
      b ≠ 0 ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      ∀ c ∈ C, LabelTail U S e c (1 - 2 * s + floorTrimLoss s a) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let k (n : ℕ) := floorTrimCount s ((x n : ℝ) / n)
  let T (n : ℕ) := ⌊s * n⌋₊
  let W (n i : ℕ) := T n - i * x n
  let V (n i : ℕ) := T n - (k n - 1 - i) * x n
  have hno : ¬ G15PairAllowance (U := U) S x k T := by
    intro hpair
    obtain ⟨A, hA₁, hA₂, hbound⟩ := floor_reverse_trim_bound hP hl hu ha hx hpair
    exact (hr A hA₁ (by linarith)).not_ge (hm.trans hbound)
  unfold G15PairAllowance at hno
  push Not at hno
  obtain ⟨δ, hδ, hbad⟩ := hno
  let Bad (n i : ℕ) := i < k n ∧ (1 / 2 + δ) * (x n : ℝ) <
    ((rowResidues (S n) (x n) (W n i)).card : ℝ) + (rowResidues (S n) (x n) (V n i)).card
  have hev : ∀ᶠ n in U, ∃ i, Bad n i := hbad
  let I (n : ℕ) := Classical.epsilon (Bad n)
  have hI : ∀ᶠ n in U, Bad n (I n) := hev.mono fun _ h => Classical.epsilon_spec h
  have hperiod : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n :=
    hx.mono fun _ hn => ⟨hn, Row2.leastPositive_mem hn⟩
  obtain ⟨hB, hH⟩ := floor_reverse_pair_budgets hP hl hu ha hx
  have hbudget : ∀ᶠ n in U, 2 * (W n (I n) + V n (I n)) + 1 ≤ n + x n := by
    filter_upwards [hB, hI] with n hn hi
    exact hn.2 (I n) hi.1
  have hheight (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in U,
      (W n (I n) : ℝ) + V n (I n) - 3 * (x n : ℝ) / 2 ≤
        (1 - 2 * s + floorTrimLoss s a + ε) * n := by
    filter_upwards [hH ε hε, hI] with n hn hi
    rw [← Nat.cast_add]
    exact hn (I n) hi.1
  exact T2.actual_halfPair_tail_of_eventual_height hP hd hδ hperiod hbudget hheight
    (hI.mono fun _ h => h.2)

end Erdos361.Reciprocal
