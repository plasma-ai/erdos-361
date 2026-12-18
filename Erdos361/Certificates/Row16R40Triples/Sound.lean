module

public import Erdos361.Certificates.Row16R40Triples.Data
public import Erdos361.Certificates.Dense.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the small R40 triple census -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row16R40Triples

private theorem hit_of_hitOK {d b h r : ℕ} {C : List ℕ} (hcheck : hitOK d b C h r = true) :
    ∃ i ∈ C, ∃ j ∈ C, (i + j + h * r) % d = b := by
  obtain ⟨i, hi, hpair⟩ := List.any_eq_true.mp hcheck
  obtain ⟨j, hj, hhit⟩ := List.any_eq_true.mp hpair
  exact ⟨i, hi, j, hj, Nat.beq_eq.mp hhit⟩

private theorem firstHit_ok {d b r : ℕ} {C : List ℕ} (hh : 0 < firstHit d b C r) :
    hitOK d b C (firstHit d b C r) r = true := by
  unfold firstHit at hh ⊢
  cases h : (List.range' 1 d).find? (fun k => hitOK d b C k r) with
  | none => simp [h] at hh
  | some k =>
    simpa only [h, Option.getD_some] using List.find?_some h

private theorem val_width (u : NQ) (h : ℕ) (hu : 2 * u.val ≤ 1) :
    (width u h).val = max 0 (u.val - (1 - 2 * u.val) / (h : ℚ)) := by
  by_cases hh : h = 0
  · simp [width, hh, NQ.val_nonneg u]
  simp only [width, ite_eq_right hh, NQ.val_tsub, NQ.val_mul, NQ.val_ofNat,
    NQ.val_ofFrac 1 (Nat.pos_of_ne_zero hh), Nat.cast_one, Nat.cast_ofNat]
  rw [max_eq_left (sub_nonneg.mpr hu), mul_one_div, max_comm]

private theorem val_score (d b : ℕ) (C : List ℕ) (u : NQ)
    (hC : C.Nodup) (hu : 2 * u.val ≤ 1) :
    (score d b C u).val = ∑ r ∈ C.toFinset, max 0 (u.val - (1 - 2 * u.val) / (firstHit d b C r : ℚ)) := by
  unfold score
  have hfold (l : List ℕ) :
      ((l.map fun r => width u (firstHit d b C r)).foldr NQ.add (NQ.ofNat 0)).val =
        (l.map fun r => max 0 (u.val - (1 - 2 * u.val) / (firstHit d b C r : ℚ))).sum := by
    induction l with
    | nil => simp [NQ.val_ofNat]
    | cons r l ih => simp only [List.map_cons, List.foldr_cons, NQ.val_add, val_width _ _ hu,
        ih, List.sum_cons]
  rw [hfold, ← List.sum_toFinset _ hC]

/-- A saturated small triple support has verified complementary hits and its
weighted width is strictly below the benchmark on the selected cutoff block. -/
theorem support_bound {d b : ℕ} {l u : NQ} {E : Finset ℕ}
    (hdb : (d, b) ∈ orders) (hlu : (l, u) ∈ blocks knots)
    (hE : E ⊆ Finset.Ioo 0 d) (hcard : E.card = (d + 1) / 3 - 1)
    (hmiss : Dense.Admissible d b E)
    (hl : (1 / 6 : ℚ) ≤ 2 * l.val) (hu : 2 * u.val ≤ 1) :
    ∃ h : ℕ → ℕ,
      (∀ r < d, r ∉ insert 0 E → ∃ i ∈ insert 0 E, ∃ j ∈ insert 0 E, (i + j + r) % d = b) ∧
      (∀ r ∈ insert 0 E, 0 < h r → ∃ i ∈ insert 0 E, ∃ j ∈ insert 0 E, (i + j + h r * r) % d = b) ∧
      (∑ r ∈ insert 0 E, max 0 (u.val - (1 - 2 * u.val) / (h r : ℚ))) <
        (d : ℚ) * ((2 * l.val - 1 / 6) / 7) := by
  classical
  let A := E.sort (· ≤ ·)
  let C := 0 :: A
  have hlen : A.length = (d + 1) / 3 - 1 := by simpa only [A, Finset.length_sort] using hcard
  have hlevel := Dense.mem_levels (level d b) rfl (fun _ => rfl) A
    (Dense.sort_pairwise E)
    (fun r hr => Finset.mem_Ioo.mp (hE ((Finset.mem_sort _).mp hr)))
    (fun x hx y hy z hz =>
      hmiss x (by simpa only [A, List.mem_cons, Finset.mem_sort, Finset.mem_insert] using hx)
        y (by simpa only [A, List.mem_cons, Finset.mem_sort, Finset.mem_insert] using hy)
        z (by simpa only [A, List.mem_cons, Finset.mem_sort, Finset.mem_insert] using hz))
  rw [hlen] at hlevel
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp data_ok (d, b) hdb) A hlevel) (l, u) hlu
  change supportOK d b C l u = true at hcheck
  obtain ⟨hcomplement, hscore⟩ := Bool.and_eq_true_iff.mp hcheck
  have hC : C.toFinset = insert 0 E := by simp [C, A]
  have hnodup : C.Nodup := by
    have hzero : 0 ∉ E := fun h => (Finset.mem_Ioo.mp (hE h)).1.false
    simp [C, A, hzero]
  have hmem (r : ℕ) : r ∈ C ↔ r ∈ insert 0 E := by
    rw [← hC, List.mem_toFinset]
  refine ⟨firstHit d b C, ?_, ?_, ?_⟩
  · intro r hr hrC
    have hcheck := List.all_eq_true.mp hcomplement r (List.mem_range.mpr hr)
    rw [Bool.or_eq_true] at hcheck
    rcases hcheck with h | h
    · exact (hrC ((hmem r).mp (List.contains_iff_mem.mp h))).elim
    · obtain ⟨i, hi, j, hj, hmod⟩ := hit_of_hitOK h
      exact ⟨i, (hmem i).mp hi, j, (hmem j).mp hj, by simpa only [one_mul] using hmod⟩
  · intro r _ hr
    obtain ⟨i, hi, j, hj, hmod⟩ := hit_of_hitOK (firstHit_ok hr)
    exact ⟨i, (hmem i).mp hi, j, (hmem j).mp hj, hmod⟩
  · have h := (NQ.lt_iff _ _).mp hscore
    rw [val_score _ _ _ _ hnodup hu, hC, NQ.val_mul, NQ.val_ofFrac _ (by decide : 0 < 7),
      NQ.val_tsub, NQ.val_mul, NQ.val_ofNat, NQ.val_ofFrac _ (by decide : 0 < 6)] at h
    change _ < (d : ℚ) / 7 * max (2 * l.val - 1 / 6) 0 at h
    rw [max_eq_left (sub_nonneg.mpr hl)] at h
    convert h using 1
    ring

end Erdos361.Certificates.Row16R40Triples
