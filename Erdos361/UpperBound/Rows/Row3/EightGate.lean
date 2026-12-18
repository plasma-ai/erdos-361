module

public import Erdos361.UpperBound.Rows.Row3.TripledCores
public import Erdos361.UpperBound.Rows.Row3.EightZero
public import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Extracting the order-eight projected pair for row 3 -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A15

/-- The physical bound in the four-slot case of the actual order-eight pair. -/
def EightFourSlots : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a u : ℝ}
    (Q : Row20.ActualOrderEightPair U S u),
    StandingProfile U S P a → (∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → a ≤ 19 / 440 → 0 ≤ u → u ≤ 67 / 220 → Q.rightLabels.card = 3 →
    (∀ᶠ n : ℕ in U, Q.larger n ≤ ⌊67 / 220 * (n : ℝ)⌋₊ ∧
      (24 / 67 : ℝ) * leastPositive (S n) <
        (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).card +
          (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).card) →
    P (67 / 220) ≤ 3 / 55

private theorem slot_excess_of_finite {S : AddSubmonoid ℕ} {x T V : ℕ} (hx : x ∈ S) (hx₀ : 0 < x)
    (hdiv : 8 ∣ x) {X Y : Finset (ZMod 8)}
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = X)
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = Y)
    (hex : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    8 * 179 < 500 * (X.card + Y.card) := by
  have hrow {W : ℕ} {Z : Finset (ZMod 8)}
      (hZ : (rowResidues S x W).image (ZMod.cast : ZMod x → ZMod 8) = Z) :
      (rowResidues S x W).card ≤ Z.card * (x / 8) := by
    rw [← sum_card_windowFiber (T := W) hx hx₀ hdiv, hZ, ← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun α _ => card_windowFiber_le_div (by decide) hdiv W α
  have hrows : (rowResidues S x T).card + (rowResidues S x V).card ≤ (X.card + Y.card) * (x / 8) := by
    have := hrow hX
    have := hrow hY
    rw [add_mul]
    omega
  have hdiv' : ((8 * (x / 8) : ℕ) : ℝ) = x := by exact_mod_cast Nat.mul_div_cancel' hdiv
  have hrows' : ((rowResidues S x T).card : ℝ) + (rowResidues S x V).card ≤
      ((X.card + Y.card) * (x / 8) : ℕ) := by exact_mod_cast hrows
  have hlt : ((8 * 179 * (x / 8) : ℕ) : ℝ) < ((500 * (X.card + Y.card) * (x / 8) : ℕ) : ℝ) := by
    push_cast at hdiv' hrows' ⊢
    nlinarith only [hex, hdiv', hrows']
  exact Nat.lt_of_mul_lt_mul_right (a := x / 8) (by exact_mod_cast hlt)

/-- An order-eight violation has fixed ordered supports. The three-slot case is
excluded by the complete zero tail; only the four-slot comparison is required. -/
theorem eightGate_of_four_slots (hfour : EightFourSlots) : EightGate := by
  classical
  intro U S P a hP hclass ha ha' hex η hη
  let x (n : ℕ) := leastPositive (S n)
  let good (n T V : ℕ) : Prop :=
    T ≤ V ∧ V ≤ ⌊67 / 220 * (n : ℝ)⌋₊ ∧ 3 * (T + V) + 1 ≤ n + x n ∧
      ActualTripledQuotient (S n) n (x n) 8 T V ∧
      (24 / 67 : ℝ) * x n < (rowResidues (S n) (x n) T).card + (rowResidues (S n) (x n) V).card
  have hsymm {n T V : ℕ} (h : ActualTripledQuotient (S n) n (x n) 8 T V) :
      ActualTripledQuotient (S n) n (x n) 8 V T := by
    have hcomm {d : ℕ} (A B : Finset (ZMod d)) : tripled A B = tripled B A := by
      unfold tripled
      rw [add_comm A B]
    unfold ActualTripledQuotient at h ⊢
    simpa only [hcomm (rowResidues (S n) (x n) T) (rowResidues (S n) (x n) V),
      hcomm ((rowResidues (S n) (x n) T).image (ZMod.cast : ZMod (x n) → ZMod 8))
        ((rowResidues (S n) (x n) V).image (ZMod.cast : ZMod (x n) → ZMod 8))] using h
  suffices hgood : ∀ᶠ n : ℕ in U, ¬ ∃ T V, good n T V by
    filter_upwards [hgood] with n hn T V hT hV hbud hQ
    by_contra! hviol
    have hlow : (24 / 67 : ℝ) * x n < (rowResidues (S n) (x n) T).card +
        (rowResidues (S n) (x n) V).card := by
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) (Nat.cast_nonneg _)).trans_lt hviol
    rcases le_total T V with h | h
    · exact hn ⟨T, V, h, hV, hbud, hQ, hlow⟩
    · exact hn ⟨V, T, h, hT, by simpa only [add_comm V T] using hbud, hsymm hQ,
        by simpa only [add_comm ((rowResidues (S n) (x n) V).card : ℝ)] using hlow⟩
  by_contra hnot
  have hbad : ∀ᶠ n : ℕ in U, ∃ T V, good n T V := by
    simpa only [not_not] using (Ultrafilter.eventually_not.mpr hnot)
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
  obtain ⟨u, hu₀, hu, hlim⟩ := boundedTendsto U (fun n => (V n : ℝ) / n) 0 (67 / 220) (by
    filter_upwards [hgood, hP.le_atTop (eventually_gt_atTop 0)] with n hn hpos
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos'.le, (div_le_iff₀ hpos').mpr ?_⟩
    exact (Nat.le_floor_iff (mul_nonneg (by norm_num) hpos'.le)).mp hn.2.1)
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ :=
    exists_fixed_tripled_labels (hgood.mono fun _ h => h.2.2.2.1)
  have hfinite : ∀ᶠ n : ℕ in U, (179 / 500 : ℝ) * x n <
      (rowResidues (S n) (x n) (T n)).card + (rowResidues (S n) (x n) (V n)).card :=
    hgood.mono fun _ h => (mul_le_mul_of_nonneg_right
      (by norm_num : (179 / 500 : ℝ) ≤ 24 / 67) (Nat.cast_nonneg _)).trans_lt h.2.2.2.2
  have hslot : 8 * 179 < 500 * (X.card + Y.card) := by
    obtain ⟨n, hn, hlab, hfin⟩ := (hclass.and (hlabels.and hfinite)).exists
    exact slot_excess_of_finite (Row2.leastPositive_mem hn.2) hn.2 hlab.1 hlab.2.2.1 hlab.2.2.2 hfin
  let Q : Row20.ActualOrderEightPair U S u :=
    ⟨T, V, b, X, Y, hX, hY, hmiss, haper, hslot, hlim, hlabels,
      hgood.mono fun _ h => ⟨h.1, h.2.2.1⟩, hfinite⟩
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ h => (by norm_num : 420 ∣ 60060).trans h.1
  obtain ⟨hb, hX, hcard, -, -⟩ := Q.orderEight_labels h420
  rcases hcard with h2 | h3
  · have hb' : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := Q.labels.mono fun _ h => h.2.1.trans hb
    have h := profile_le_of_eight_three_slots (T := T) (V := V) hP ha ha' hb' (by
      filter_upwards [hclass, Q.labels, hgood] with n hn hl hg
      exact ⟨Row2.leastPositive_mem hn.2, hn.2, hl.1, hg.2.2.1, hl.2.2.1.trans hX,
        (congrArg Finset.card hl.2.2.2).trans h2, hg.2.2.2.2⟩)
    linarith
  · exact hex.not_ge (hfour Q hP hclass ha ha' hu₀ hu h3 (hgood.mono fun _ h => ⟨h.2.1, h.2.2.2.2⟩))

end Erdos361.Row3
