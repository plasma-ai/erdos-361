module

public import Erdos361.Certificates.LowBandsDense.Band5ShiftedScan

/-! # Onset counts for the larger sparse Band 5 periodic quotients

At orders sixteen, seventeen, and eighteen, the strip comparison uses only the number
of labels with short absent pure words. The existing shifted support enumeration
accounts for all aperiodic rows at the compatible targets.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5PeriodicHigh

open Band5ShiftedScan Kernel

/-- Labels with an absent pure word of length between two and the given bound. -/
def absentBy (d bound : ℕ) (A : List ℕ) : List ℕ :=
  A.filter fun i => (List.range' 2 (bound - 1)).any fun h => !(A.contains ((h * i) % d))

/-- The short absent-word counts used in the sparse strip comparisons. -/
def shapeOK (d : ℕ) (A : List ℕ) : Bool :=
  let n₂ := (absentBy d 2 A).length
  let n₃ := (absentBy d 3 A).length
  match d with
  | 16 => decide (A.length ≤ 4 ∨ 2 ≤ n₂ ∨ (1 ≤ n₂ ∧ 3 ≤ n₃))
  | 17 => decide (A.length ≤ 4 ∨ (A.length = 5 ∧ (2 ≤ n₂ ∨ (1 ≤ n₂ ∧ 4 ≤ n₃))) ∨
      (A.length = 6 ∧ 3 ≤ n₂ ∧ 4 ≤ n₃ ∧ 5 ≤ (absentBy d 6 A).length))
  | 18 => decide (A.length ≤ 4 ∨ (A.length = 5 ∧ 1 ≤ n₂) ∨ (A.length = 6 ∧ 3 ≤ n₂))
  | _ => false

/-- Check each support once. Short absent words depend on the support, so only a support
failing those counts needs its marks and aperiodicity tested. -/
def checked (d b : ℕ) : Bool :=
  (supports d 0 3 false d [[]]).all fun E =>
    shapeOK d (0 :: E) ||
      let R := reach d E 3
      (0 :: E).all (fun r => hit R (shiftedTarget d b r)) || !aperiodic d R

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked_sixteen :
    checked 16 0 = true ∧ checked 16 4 = true ∧ checked 16 8 = true ∧ checked 16 12 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked_seventeen : checked 17 1 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked_eighteen : checked 18 6 = true ∧ checked 18 12 = true := by
  decide +kernel

/-- A shifted comparison with a checked order and target gives the short absent-word counts. -/
theorem shape_of_support {d b : ℕ} [NeZero d] {A : Finset (ZMod d)} {r : ZMod d}
    (hcheck : checked d b = true) (hA : Support d 3 A) (hr : r ∈ A)
    (hmiss : ¬ WordSum A 3 ((b : ZMod d) - (r + r))) :
    shapeOK d (0 :: labelList A) = true := by
  have hE : labelList A ∈ supports d 0 3 false d [[]] :=
    labelList_mem_supports hA.zero_mem (by decide) hA.card fun P j Q h => by
      rw [extendsOK, prefix_size hA.zero_mem hA.card h]
      rfl
  have hm := mem_shiftedCases_of_support hA hr hmiss
  unfold shiftedCases at hm
  have h := (List.mem_filter.mp hm).2
  have hhit : hit (reach d (labelList A) 3) (shiftedTarget d b r.val) = false := by
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have ha := (Bool.and_eq_true_iff.mp h).2
  have ht := List.all_eq_true.mp hcheck _ hE
  have hrlist := (mem_iff_val hA.zero_mem r).mp hr
  have hnot : (0 :: labelList A).all (fun j => hit (reach d (labelList A) 3) (shiftedTarget d b j)) =
      false := by
    cases hh : (0 :: labelList A).all (fun j => hit (reach d (labelList A) 3) (shiftedTarget d b j))
    · rfl
    · have := List.all_eq_true.mp hh _ hrlist
      rw [hhit] at this
      contradiction
  simpa only [hnot, ha, Bool.not_true, Bool.or_false] using ht

end Erdos361.Certificates.LowBandsDense.Band5PeriodicHigh
