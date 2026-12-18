module

public import Erdos361.Certificates.Row16R40Envelope.Checker
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Interpreting the checked R40 occupancy integral -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row16R40Envelope

/-- The kernel's cap dominates each possible order term. -/
theorem term_le_occupancy {e b k h f : ℕ} (hf : 0 < f) (hfe : f ∣ e)
    (hfk : f ≤ k) (hno : ¬ (e / f) ∣ b) :
    f * (1 + (k / f - 1) / h) ≤ occupancy e b k h := by
  have hm : f ∈ List.range' 1 k := List.mem_range'.mpr ⟨f - 1, by omega, by omega⟩
  have hfmod : e % f == 0 := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hfe)
  have hbmod : (b % (e / f) == 0) = false := Bool.eq_false_iff.mpr fun h =>
    hno (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h))
  have hmem : f ∈ (List.range' 1 k).filter (kernelOK e b) := List.mem_filter.mpr
    ⟨hm, by simp [kernelOK, show (e % f == 0) = true from hfmod, hbmod]⟩
  unfold occupancy
  generalize hL : (List.range' 1 k).filter (kernelOK e b) = L at hmem ⊢
  clear hL
  induction L with
  | nil => simp at hmem
  | cons r L ih =>
    rcases List.mem_cons.mp hmem with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The real cutoff sees the same mesh point as the literal arithmetic. -/
theorem cast_point (u B : NQ) (m j : ℕ) :
    ((point u B m j).val : ℝ) =
      if j = 0 then 0 else min (u.val : ℝ) ((B.val : ℝ) / (word m (j - 1) : ℝ)) := by
  by_cases hj : j = 0
  · simp only [point, ite_eq_left hj, NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero]
  · simp only [point, ite_eq_right hj, NQ.val_min, NQ.val_divNat, Rat.cast_min, Rat.cast_div,
      Rat.cast_natCast]

/-- The mesh points increase from zero to the given cutoff when the first word
fits the complementary budget. -/
theorem point_mono (u B : NQ) (m : ℕ) : Monotone fun j => ((point u B m j).val : ℝ) := by
  intro i j hij
  change ((point u B m i).val : ℝ) ≤ (point u B m j).val
  rw [cast_point, cast_point]
  have hu : 0 ≤ (u.val : ℝ) := by exact_mod_cast NQ.val_nonneg u
  have hB : 0 ≤ (B.val : ℝ) := by exact_mod_cast NQ.val_nonneg B
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    split_ifs
    · exact le_rfl
    · exact le_min hu (by positivity)
  · have hj : j ≠ 0 := by omega
    rw [ite_eq_right hi, ite_eq_right hj]
    have hw : word m (j - 1) ≤ word m (i - 1) := max_le_max_left _ (by omega)
    exact min_le_min_left _
      (div_le_div_of_nonneg_left hB (by unfold word; positivity) (Nat.cast_le.mpr hw))

theorem point_last {u B : NQ} {m : ℕ} (hm : 0 < m) (huB : (u.val : ℝ) ≤ B.val) :
    ((point u B m m).val : ℝ) = (u.val : ℝ) := by
  rw [cast_point, ite_eq_right hm.ne', show word m (m - 1) = 1 by unfold word; omega,
    Nat.cast_one, div_one, min_eq_left huB]

theorem point_budget (u B : NQ) (m j : ℕ) :
    (word m j : ℝ) * ((point u B m (j+1)).val : ℝ) ≤ (B.val : ℝ) := by
  rw [cast_point, ite_eq_right (by omega), Nat.add_sub_cancel]
  have hw : (0 : ℝ) < word m j := by unfold word; positivity
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hw.le).trans_eq (by field_simp)

theorem cast_score (e b k m : ℕ) (u B : NQ) :
    ((score e b k m u B).val : ℝ) =
      ∑ j ∈ Finset.range m, (occupancy e b k (word m j) : ℝ) *
        (((point u B m (j+1)).val : ℝ) - (point u B m j).val) := by
  unfold score
  have hr : (List.range m).toFinset = Finset.range m := by ext; simp
  rw [← hr, List.sum_toFinset _ List.nodup_range]
  have hfold (J : List ℕ) :
      ((((J.map fun j =>
          NQ.nsmul (occupancy e b k (word m j)) ((point u B m (j+1)).tsub (point u B m j))).foldr
          NQ.add (NQ.ofNat 0)).val) : ℝ) =
        (J.map fun j => (occupancy e b k (word m j) : ℝ) *
          (((point u B m (j+1)).val : ℝ) - (point u B m j).val)).sum := by
    induction J with
    | nil => simp [NQ.val_ofNat]
    | cons j J ih =>
      simp only [List.map_cons, List.foldr_cons, NQ.val_add, Rat.cast_add, NQ.val_nsmul,
        Rat.cast_mul, Rat.cast_natCast, NQ.val_tsub, Rat.cast_max, Rat.cast_zero, Rat.cast_sub,
        List.sum_cons, ih, max_eq_left (sub_nonneg.mpr (point_mono u B m (by omega : j ≤ j+1)))]
  exact hfold _

end Erdos361.Certificates.Row16R40Envelope
