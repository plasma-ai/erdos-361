module

public import Erdos361.Exact.LongThirdData
import Erdos361.Exact.LongThirdGap
import all Erdos361.Exact.SevenProfileMid
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three mixed windows on the extended one-third plateau -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A label in the shorter support carries at most three sixteenths
by the gap. A label only in the top support carries at most one eighth.
Thus the two top slots and the shorter slot each cost one sixteenth
per label, too little for the mass of the prefix. -/
theorem long_third_mixed (D : LongThirdData U S P a s) (hl : 1 / 12 ≤ a) (hu : a ≤ 1 / 8) :
    2 * windowMass P a s + windowMass P a (s - a) ≤ a := by
  classical
  by_contra! hgt
  set δ := 2 * windowMass P a s + windowMass P a (s - a) - a
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hy := leastPositive_actualPeriod D.hP D.ha
  have hs : 0 ≤ s := by linarith [D.hl]
  let t : Fin 3 → ℝ := ![s, s, s - a]
  have ht (i : Fin 3) : 0 ≤ t i := by
    fin_cases i <;> simp [t] <;> linarith [D.hl]
  have hsum : ∑ i, t i ≤ 1 + a := by simp [t, Fin.sum_univ_three]; linarith [D.hu]
  have hmass : ∑ i, windowMass P a (t i) = a + δ := by
    simp [t, Fin.sum_univ_three, δ]
    ring
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) D.hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, -, hT, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 t
    D.hP.toIsProfile hy hone (by linarith) ht hsum
  obtain ⟨e, b, A, -, he, -, -, hproj, ⟨-, hed, -⟩, ⟨-, hrank, -, hsub⟩, -, -, -⟩ :=
    T3.saturatedTriple 420 U S P a _ a δ t T D.hP (D.hS.mono fun _ h => h.1) hy hT hbudget
      (fun i j h => Eventually.of_forall (hnest i j h)) hmass hδ
  have hsame : A 1 = A 0 := (hsub 1 0 le_rfl).antisymm (hsub 0 1 le_rfl)
  rw [Fin.sum_univ_three, hsame] at hrank
  have hrank' : ((A 0).card : ℝ) + (A 0).card + (A 2).card = e + 1 := by
    exact_mod_cast hrank
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  have hbound (r : ZMod e) : μ r ≤ (if r ∈ A 0 then 1 / 8 else 0) +
      (if r ∈ A 2 then 1 / 16 else 0) := by
    by_cases hr : 0 < μ r
    · have hpack := (labelPacking he D.hP hs hL hr).1
      have hmem (i : Fin 3) (hi : lam r < t i) : r ∈ A i :=
        seven_label_mem (x := fun n => leastPositive (S n)) hL hr (hT i)
          (hproj.mono fun _ hn => ⟨hn.1, hn.2.2.1 i⟩) hi
      rw [ite_eq_left (hmem 0 (show lam r < s by linarith))]
      by_cases h : r ∈ A 2
      · rw [ite_eq_left h]
        linarith [long_third_gap D hL r, D.hu]
      · have hmin : s - a ≤ lam r := le_of_not_gt fun hlt => h (hmem 2 hlt)
        rw [ite_eq_right h]
        linarith
    · split_ifs <;> linarith
  have htotal := Finset.sum_le_sum (s := Finset.univ) fun r _ => hbound r
  rw [sum_labelMass D.hP.toIsProfile hL, D.hm, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, show (Finset.univ.filter (· ∈ A 0)) = A 0 by ext; simp,
    show (Finset.univ.filter (· ∈ A 2)) = A 2 by ext; simp] at htotal
  simp only [Finset.sum_const, nsmul_eq_mul] at htotal
  have he3 : e ≤ 3 := by exact_mod_cast (show (e : ℝ) ≤ 3 by linarith)
  exact hed (by interval_cases e <;> decide)

end Erdos361.Reciprocal
