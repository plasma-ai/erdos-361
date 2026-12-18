module

public import Erdos361.Exact.FifthProfilePrimeCheckData
import all Erdos361.Certificates.LowBandsDense.Band5Transport.Supports
import Erdos361.Certificates.LowBandsDense.Band5Transport.Segment11_1
import Erdos361.Certificates.LowBandsDense.Band5Transport.Segment13_1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict transport bounds outside the surviving fifth-band supports -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.Band5Transport

/-- Require a strict gap below the interval bound, including at the left endpoint. -/
private def strictSegment (p : ℕ) : Segment :=
  ⟨4 / 21, 1 / 5, p, -(p : ℚ) / 6 - 1 / 294, false⟩

/-- Use the segment's support enumeration, testing the strengthened duals only
on the pairs to be excluded. -/
private def strictCheck (p : ℕ) (entries : List Entry)
    (strengthen : List ℕ → ℕ → Tree → Tree) : Bool :=
  entries.all fun ((A, r), tree) =>
    decide (FifthPrimeSurvivor p A r) ||
      treeOK p A r (strictSegment p) [] [] (strengthen A r tree)

private theorem strictCheck_sound {p r : ℕ} {A : List ℕ} {t : ℝ} {m z : ℕ → ℝ}
    {seg : Segment} {entries : List Entry} {strengthen : List ℕ → ℕ → Tree → Tree}
    (hc : entriesOK p seg entries = true) (he : Eligible p A r seg.restricted)
    (hcheck : strictCheck p entries strengthen = true)
    (ht : 4 / 21 ≤ t) (hu : t < 1 / 5) (hphys : Physical p A r t t m z)
    (hm : (p : ℝ) * (t - 1 / 6) ≤ (A.map m).sum) : FifthPrimeSurvivor p A r := by
  simp only [entriesOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
  obtain ⟨⟨⟨B, i⟩, tree⟩, hmem, heq⟩ := List.mem_map.mp (hc.2 _ (eligible_mem he))
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  simp only [strictCheck, List.all_eq_true] at hcheck
  rcases Bool.or_eq_true_iff.mp (hcheck ((B, i), tree) hmem) with hs | htree
  · exact of_decide_eq_true hs
  have hl : ((strictSegment p).lo : ℝ) ≤ t := by simpa [strictSegment] using ht
  have hr : t ≤ ((strictSegment p).hi : ℝ) := by simpa [strictSegment] using hu.le
  have h := treeOK_sound htree hl hr hphys (by simp) (by simp)
  norm_num [strictSegment] at h
  linarith

/-- Extra half-mass splits for the exceptional supports at prime 11. -/
private def strengthen11 (A : List ℕ) (r : ℕ) (tree : Tree) : Tree :=
  match A, r with
  | [0, 2, 3], 0 =>
    .split 0
      (.dual [(.lower, (23 / 3)), (.box 2, 1), (.box 3, 1), (.shifted [3, 3, 3, 3], (1 / 12)),
        (.shifted [2, 2, 2, 3, 3], (1 / 3)), (.sparseHalf 0, (1 / 2))])
      (.dual [(.box 2, 1), (.box 3, (112 / 15)), (.denseHalf 0, (23 / 15)),
        (.zero [3, 3, 3, 3], (28 / 15)), (.zero [2, 2, 2, 2, 2, 2], (1 / 6))])
  | [0, 3, 5], 0 =>
    .split 0
      (.dual [(.lower, (61 / 8)), (.box 3, 1), (.box 5, 1), (.shifted [3, 3, 3, 3], (3 / 16)),
        (.shifted [3, 5, 5, 5, 5], (1 / 4)), (.sparseHalf 0, (1 / 2))])
      (.dual [(.box 3, (149 / 20)), (.box 5, 1), (.denseHalf 0, (31 / 20)),
        (.zero [3, 3, 3, 3], (9 / 5)), (.zero [3, 5, 5, 5, 5], (1 / 4))])
  | [0, 3, 5, 8], 0 =>
    .split 0
      (.dual [(.lower, (20 / 3)), (.box 3, 1), (.box 5, 1), (.box 8, (1 / 3)),
        (.pair 8 8, (1 / 3)), (.shifted [3, 3, 3, 3], (1 / 4)),
        (.shifted [5, 5, 5, 8], (1 / 3)), (.sparseHalf 0, (1 / 2))])
      (.dual [(.box 3, (22 / 5)), (.box 5, 3), (.box 8, 1), (.denseHalf 0, (8 / 5)),
        (.zero [3, 3, 3, 3], (11 / 10)), (.zero [5, 5, 5, 8], 1)])
  | [0, 5, 10], 0 =>
    .split 0
      (.split 5
        (.dual [(.lower, (67 / 8)), (.box 5, (1 / 4)), (.box 10, 1),
          (.shifted [5, 10, 10, 10, 10], (1 / 4)), (.sparseHalf 0, (1 / 2)),
          (.sparseHalf 5, (3 / 8))])
        (.dual [(.box 10, 6), (.sparseHalf 0, (1 / 2)), (.denseHalf 5, (3 / 2)),
          (.dense 5 [5, 5, 5, 10, 10, 10], 2)]))
      (.dual [(.lower, (29 / 4)), (.box 5, 1), (.box 10, (7 / 4)),
        (.zero [5, 10, 10, 10, 10], (5 / 12)),
        (.zero [5, 5, 5, 5, 5, 5, 5, 10], (1 / 12))])
  | _, _ => tree

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem strict11 : strictCheck 11 entries11_1 strengthen11 = true := by
  decide +kernel

/-- Extra half-mass splits for the exceptional supports at prime 13. -/
private def strengthen13 (A : List ℕ) (r : ℕ) (tree : Tree) : Tree :=
  match A, r with
  | [0, 2, 4, 11], 0 =>
    .split 0
      (.dual [(.lower, (53 / 6)), (.box 2, (1 / 3)), (.pair 2 2, (1 / 3)), (.box 4, 1),
        (.box 11, 1), (.shifted [2, 4, 4, 4], (1 / 3)),
        (.shifted [11, 11, 11, 11, 11, 11], (1 / 6)), (.sparseHalf 0, (1 / 2))])
      (.dual [(.box 2, (34 / 15)), (.box 4, (34 / 5)), (.box 11, 1),
        (.denseHalf 0, (29 / 15)), (.zero [2, 4, 4, 4], (34 / 15)),
        (.zero [11, 11, 11, 11, 11, 11], (1 / 6))])
  | [0, 2, 11], 11 =>
    .split 0
      (.dual [(.lower, (21 / 2)), (.box 2, 1), (.box 11, 1), (.closure [2, 2], (1 / 2)),
        (.shifted [11, 11, 11, 11], (1 / 4)), (.sparseHalf 0, (1 / 2))])
      (.dual [(.lower, 10), (.box 0, (8 / 21)), (.box 2, 1), (.box 11, 1),
        (.zero [11, 11, 11, 11, 11, 11], (1 / 6)),
        (.zero [2, 2, 2, 2, 2, 2, 2], (1 / 7))])
  | [0, 4, 8, 9], 4 =>
    .split 4
      (.dual [(.lower, (91 / 10)), (.pair 0 0, (1 / 2)), (.box 8, 1), (.box 9, 1),
        (.shifted [8, 8, 8, 8], (1 / 4)), (.shifted [9, 9, 9, 9, 9], (1 / 5)),
        (.sparseHalf 4, (1 / 2))])
      (.dual [(.pair 0 0, (1 / 2)), (.box 8, (159 / 25)), (.box 9, 1),
        (.shifted [9, 9, 9, 9, 9], (1 / 5)), (.denseHalf 4, (187 / 50)),
        (.dense 4 [4, 4, 4, 4, 8, 8, 8], (53 / 25))])
  | [0, 4, 11], 11 =>
    .split 0
      (.dual [(.lower, (21 / 2)), (.box 4, 1), (.box 11, 1), (.closure [4, 4], (1 / 2)),
        (.shifted [11, 11, 11, 11], (1 / 4)), (.sparseHalf 0, (1 / 2))])
      (.dual [(.lower, (35 / 4)), (.box 4, 2), (.box 11, 1),
        (.shifted [11, 11, 11, 11], (1 / 8)), (.zero [4, 4, 4, 4, 11], (1 / 2))])
  | [0, 5, 6, 12], 0 =>
    .split 0
      (.dual [(.lower, (100 / 11)), (.box 5, 1), (.pair 6 6, (1 / 2)), (.box 12, 1),
        (.shifted [5, 5, 5, 12], (3 / 11)), (.shifted [5, 12, 12, 12, 12], (2 / 11)),
        (.sparseHalf 0, (1 / 2))])
      (.dual [(.box 5, (36 / 5)), (.pair 6 6, (1 / 2)), (.box 12, (12 / 5)),
        (.denseHalf 0, (19 / 10)), (.zero [5, 5, 5, 12], (12 / 5))])
  | _, _ => tree

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem strict13 : strictCheck 13 entries13_1 strengthen13 = true := by
  decide +kernel

/-- A competitive support at either exceptional prime is one of the surviving pairs. -/
theorem fifth_profile_prime_check {p r : ℕ} {A : List ℕ} {t : ℝ} {m z : ℕ → ℝ}
    (hp : p = 11 ∨ p = 13) (ha : Actual p A r) (ht : 4 / 21 ≤ t) (hu : t < 1 / 5)
    (hphys : Physical p A r t t m z) (hm : (p : ℝ) * (t - 1 / 6) ≤ (A.map m).sum) :
    FifthPrimeSurvivor p A r := by
  rcases hp with rfl | rfl
  · exact strictCheck_sound checked11_1 ha strict11 ht hu hphys hm
  · exact strictCheck_sound checked13_1 ha strict13 ht hu hphys hm

end Erdos361.Reciprocal
