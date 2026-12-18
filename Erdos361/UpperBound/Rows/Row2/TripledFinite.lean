module

public import Erdos361.UpperBound.Rows.Row2.ZeroScale

import Erdos361.UpperBound.Rows.Row20.SmallTripledCaps
import Erdos361.UpperBound.Rows.Row20.SmallTripledEight
import Erdos361.UpperBound.Rows.Row20.SmallTripledEighteen
import Erdos361.UpperBound.Rows.Row20.SmallTripledWidths
import Erdos361.Certificates.T6TripledWidths.SearchSmall
import Erdos361.Certificates.T6TripledWidths.SearchPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The finite tripled cap at the small Row 2 scales

A finite violation of the rate `3/8` gives an actual saturated quotient of order 8, 11, 13, 17,
18, 23, 26 or 29. Order 11 divides the target. Orders 8 and 18 use the Row 20 comparisons. At
the other orders a unit carries the core to a key of the tiny-scale tables below `1/135` and of
the small-scale tables above it.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row2

open A15 Shared Row20.TripledPrime Erdos361.Certificates.T6TripledWidths
  Erdos361.Certificates.T6SmallTripled

/-- An actual quotient whose order divides the target cannot omit it, since zero lies in both
images. -/
private theorem quotient_of_dvd_false {S : AddSubmonoid ℕ} {n x e T V : ℕ}
    (hQ : ActualTripledQuotient S n x e T V) (he : e ∣ n) : False := by
  obtain ⟨-, -, hmiss, -, -⟩ := hQ
  let π : ZMod x → ZMod e := ZMod.cast
  have hX : (0 : ZMod e) ∈ (rowResidues S x T).image π :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hY : (0 : ZMod e) ∈ (rowResidues S x V).image π :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  have hC : (0 : ZMod e) ∈ (rowResidues S x T).image π + (rowResidues S x V).image π :=
    Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
  have hC₃ := Finset.add_mem_add (Finset.add_mem_add hC hC) hC
  rw [add_zero, add_zero] at hC₃
  rw [(ZMod.natCast_eq_zero_iff n e).mpr he] at hmiss
  exact hmiss hC₃

/-- On minimum scales through `shortEnd`, every budgeted pair of cutoffs through `cutoff`
has combined occupancy at most `3/8` of the period, up to any fixed excess. -/
theorem finiteTripledGate : FiniteTripledGate := by
  intro U S P a hP hS ha₀ ha hex η hη
  have hca : cutoff = Row20.anchor := by norm_num [cutoff, Row20.anchor]
  have hexA : Row20.benchmark < P Row20.anchor := by
    rw [← hca]
    simpa [bound, Row20.benchmark] using hex
  have h420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    hS.mono fun _ h => ⟨(by norm_num : 420 ∣ 4620).trans h.1, h.2⟩
  have hshort : a ≤ Row20.shortStart := by simpa [shortEnd, Row20.shortStart] using ha
  have h8 := Row20.finiteSmallTripledEight hP h420
    (hshort.trans (by norm_num [Row20.shortStart, Row20.highStart])) hexA
  have h18 := Row20.finiteSmallTripledEighteen hP h420 hshort hexA
  have hphase {e k : ℕ} [NeZero e] (he : e ∈ [13, 17, 23, 26, 29]) (hk : (e + 1) / 3 = k + 1)
      {reps : List ℕ} (hcovered : targetsCovered 420 e reps = true)
      (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
      (hrank : (((e + 1) / 3 : ℕ) : ℝ) ≤ 3 / 8 * e)
      (htiny : WidthChecksOn 0 tinyTables e tinyHeight)
      (hsmall : WidthChecksOn (1 / 135) smallTables e smallHeight) :
      ∀ᶠ n : ℕ in U, ∀ T V : ℕ, 3 * (T + V) + 1 ≤ n + leastPositive (S n) →
        ActualTripledQuotient (S n) n (leastPositive (S n)) e T V →
        let X := (rowResidues (S n) (leastPositive (S n)) T).image
          (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
        let Y := (rowResidues (S n) (leastPositive (S n)) V).image
          (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
        (X + Y).card = (e + 1) / 3 → X.card + Y.card = (X + Y).card + 1 →
        ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) +
          (rowResidues (S n) (leastPositive (S n)) V).card ≤ 3 / 8 * leastPositive (S n) := by
    rcases le_or_gt a (1 / 135) with h | h
    · exact Row20.table_finite hP h420 (by simpa using ha₀) le_rfl h tinyTables_ok
        (Row20.keys_of_all tiny_keys he) htiny Row20.tinyHeight_cast (by norm_num) (by norm_num) hk
        hcovered hsearch hexA hrank
    · exact Row20.table_finite hP h420 (by push_cast; exact h.le) (by norm_num) hshort smallTables_ok
        (Row20.keys_of_all small_keys he) hsmall Row20.smallHeight_cast (by norm_num [Row20.shortStart])
        (by norm_num [Row20.shortStart]) hk hcovered hsearch hexA hrank
  have h13 := hphase (e := 13) (k := 3) (by decide) rfl (reps := [1]) (by decide +kernel)
    (by simpa using coreSearch13_1) (by norm_num) tiny_checks13 small_checks13
  have h17 := hphase (e := 17) (k := 5) (by decide) rfl (reps := [1]) (by decide +kernel)
    (by simpa using coreSearch17_1) (by norm_num) tiny_checks17 small_checks17
  have h23 := hphase (e := 23) (k := 7) (by decide) rfl (reps := [1]) (by decide +kernel)
    (by simpa using coreSearch23_1) (by norm_num) tiny_checks23 small_checks23
  have h26 := hphase (e := 26) (k := 8) (by decide) rfl (reps := [2]) (by decide +kernel)
    (by simpa using coreSearch26_2) (by norm_num) tiny_checks26 small_checks26
  have h29 := hphase (e := 29) (k := 9) (by decide) rfl (reps := [1]) (by decide +kernel)
    (by simpa using coreSearch29_1) (by norm_num) tiny_checks29 small_checks29
  filter_upwards [hS, hP.omits, h8, h18, h13, h17, h23, h26, h29]
    with n hSn hom h8 h18 h13 h17 h23 h26 h29
  intro u v hu hv hbud
  wlog huv : u ≤ v generalizing u v with H
  · have h := H v u hv hu (by omega) (by omega)
    linarith
  have hx₀ : (0 : ℝ) ≤ leastPositive (S n) := Nat.cast_nonneg _
  by_contra hgt
  have hviol : Row20.SmallTripledRate.small.numerator * leastPositive (S n) <
      Row20.SmallTripledRate.small.denominator *
        ((rowResidues (S n) (leastPositive (S n)) u).card + (rowResidues (S n) (leastPositive (S n)) v).card) := by
    have h : (3 : ℝ) * leastPositive (S n) < 8 * (((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) +
        (rowResidues (S n) (leastPositive (S n)) v).card) := by
      nlinarith [mul_nonneg hη.le hx₀]
    change 3 * leastPositive (S n) < 8 * _
    exact_mod_cast h
  obtain ⟨e, he, hQ, hcard, hslots⟩ := Row20.exists_smallTripledQuotient .small hom
    ((by norm_num : 420 ∣ 4620).trans hSn.1) (leastPositive_mem hSn.2) hSn.2 hbud hviol
  have hle : ((rowResidues (S n) (leastPositive (S n)) u).card : ℝ) +
      (rowResidues (S n) (leastPositive (S n)) v).card ≤ 3 / 8 * leastPositive (S n) := by
    simp only [Row20.SmallTripledRate.orders, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := h8 u v huv (by rw [← hca]; exact hv) hbud hQ (by omega)
      linarith
    · exact (quotient_of_dvd_false hQ ((by norm_num : 11 ∣ 4620).trans hSn.1)).elim
    · exact h13 u v hbud hQ hcard hslots
    · exact h17 u v hbud hQ hcard hslots
    · exact h18 u v hbud hQ hcard (by omega)
    · exact h23 u v hbud hQ hcard hslots
    · exact h26 u v hbud hQ hcard hslots
    · exact h29 u v hbud hQ hcard hslots
  exact hgt (hle.trans (mul_le_mul_of_nonneg_right (by linarith) hx₀))

end Erdos361.Row2
