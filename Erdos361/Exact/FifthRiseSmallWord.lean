module

public import Erdos361.Exact.FifthRiseProjection
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Projecting consecutive windows below the anchor on the rise to two fifths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a r s : ℝ}

/-- The endpoints of successive windows descending from the anchor. -/
noncomputable def fifthRiseCut (a : ℝ) (i : ℕ) : ℝ :=
  23 / 60 - i * a

/-- The mass of the window ending at the indicated cutoff. -/
noncomputable def fifthRiseWindow (P : ℝ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  windowMass P a (fifthRiseCut a i)

/-- All windows down to the minimum must carry at least one twelfth. -/
theorem fifth_rise_small_sum (D : FifthRiseData U S P a r s) (k : ℕ)
    (hk : 23 / 60 - k * a ≤ a) :
    1 / 12 ≤ ∑ i ∈ Finset.range k, fifthRiseWindow P a i := by
  have hm : 1 / 12 ≤ P (23 / 60) := by
    linarith only [D.hm, profile_sub_le D.hP.toIsProfile D.hl.le]
  rw [windowTelescoping D.hP _ k hk] at hm
  exact hm

theorem fifth_rise_small_mono (D : FifthRiseData U S P a r s) {i j : ℕ} (h : i ≤ j) :
    fifthRiseWindow P a j ≤ fifthRiseWindow P a i :=
  (windowMassBounds U S P _ a D.hP.toIsProfile (leastPositive_actualPeriod D.hP D.ha)).1
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) D.ha.le) _)

theorem fifth_rise_small_pair (D : FifthRiseData U S P a r s) (i j : ℕ)
    (h : 2 * (fifthRiseCut a i + fifthRiseCut a j) ≤ 1 + a) :
    fifthRiseWindow P a i + fifthRiseWindow P a j ≤ a / 2 := by
  have ht (k : ℕ) : 2 * fifthRiseCut a k ≤ 1 + a := by
    unfold fifthRiseCut
    linarith only [D.ha, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) D.ha.le]
  exact windowPairCap_signed D.hP.toIsProfile D.ha.le (fifth_rise_pair D) (ht i) (ht j) h

/-- Use the interior cutoff in the first slot. Its mass dominates the
window at the anchor, and the other slots can stay at their original cutoffs. -/
theorem fifth_rise_small_word (D : FifthRiseData U S P a r s) (l : List ℕ)
    (hl : ∀ i ∈ l, 0 ≤ fifthRiseCut a i) (hb : r + (l.map (fifthRiseCut a)).sum ≤ 1 + a) :
    fifthRiseWindow P a 0 + (l.map (fifthRiseWindow P a)).sum ≤ a := by
  have hm : fifthRiseWindow P a 0 ≤ windowMass P a r := by
    apply (windowMassBounds U S P _ a D.hP.toIsProfile (leastPositive_actualPeriod D.hP D.ha)).1
    simpa [fifthRiseCut] using D.hl.le
  have hw := fifth_rise_word D (l.map (fifthRiseCut a)) (by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    exact hl i hi) hb
  rw [List.map_map] at hw
  exact (add_le_add_left hm _).trans hw

/-- Check a family of words using a common lower bound on the cutoffs. -/
theorem fifth_rise_small_words (D : FifthRiseData U S P a r s) {k : ℕ}
    (hk : (k : ℝ) * a ≤ 23 / 60) (rows : List (List ℕ))
    (hi : ∀ t ∈ rows, ∀ i ∈ t, i ≤ k)
    (hw : ∀ t ∈ rows, r + (t.map (fifthRiseCut a)).sum ≤ 1 + a) :
    ∀ t ∈ rows, fifthRiseWindow P a 0 + (t.map (fifthRiseWindow P a)).sum ≤ a := by
  intro t ht
  refine fifth_rise_small_word D t (fun i hi' => ?_) (hw t ht)
  exact sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi t ht i hi')) D.ha.le).trans hk)

end Erdos361.Reciprocal
