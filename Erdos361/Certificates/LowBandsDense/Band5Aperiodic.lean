module

public import Erdos361.Certificates.LowBandsDense.Band5ScanCoverage
public import Erdos361.Certificates.LowBandsDense.Band5FastEnumeration
public import Erdos361.Certificates.LowBandsDense.Band5Onset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The preliminary and onset comparisons for a checked shifted slice -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5ShiftedScan

open Kernel

/-- The preliminary scale multiplies physical label masses by the following integer. -/
def massScale : ℕ := 529200

/-- A support passes the preliminary scan or has a stored onset certificate. -/
def PreliminaryOrKey {d : ℕ} (b : ℕ) (A : Finset (ZMod d)) (r : ZMod d) : Prop :=
  passesPreliminary d b r.val (labelList A) = true ∨
    reach d (labelList A) 1 ∈ Band5Onset.survivorMasks d b r.val

/-- A transformed mark covers every admissible support with the shifted omission. -/
def CoversMark (d b : ℕ) (r : ZMod d) : Prop :=
  ∀ A, Support d 3 A → r ∈ A → ¬ WordSum A 3 ((b : ZMod d) - (r + r)) →
    PreliminaryOrKey b A r

/-- The preliminary scan or the stored dual bounds the physical mass. -/
theorem sum_le_of_preliminary_or_key {d b : ℕ} [NeZero d]
    {A : Finset (ZMod d)} {r : ZMod d} {a : ℝ} {m z : ℕ → ℝ}
    (hcoverage : PreliminaryOrKey b A r)
    (hpre : PreliminaryCaps d b r.val (labelList A) (fun i => (massScale : ℝ) * m i))
    (hphys : Band5Onset.Physical d b r.val (0 :: labelList A) a m z) :
    ((0 :: labelList A).map m).sum ≤ (d : ℝ) / 42 := by
  rcases hcoverage with hprecheck | hkey
  · have hnodup : (0 :: labelList A).Nodup := List.nodup_cons.mpr
      ⟨fun h => (Nat.lt_irrefl 0) (labelList_range h).1, (labelList_pairwise A).nodup⟩
    have hsum := passesPreliminary_sound hnodup hpre hprecheck
    rw [List.sum_map_mul_left, Nat.mul_div_assoc d (by decide : 8 ∣ units)] at hsum
    norm_num [massScale, units] at hsum ⊢
    linarith
  · obtain ⟨⟨D, B, R, mask⟩, hmem, hk⟩ := List.mem_filterMap.mp hkey
    have heq : D = d ∧ B = b ∧ R = r.val ∧ mask = reach d (labelList A) 1 := by
      by_cases h : D = d ∧ B = b ∧ R = r.val
      · exact ⟨h.1, h.2.1, h.2.2, by simpa [h] using hk⟩
      · simp [h, Bool.and_eq_true, and_assoc] at hk
    have hkey' : (d, b, r.val, reach d (labelList A) 1) ∈ Band5Onset.survivors := by
      simpa only [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2] using hmem
    have hlabels : Band5Onset.labels d (reach d (labelList A) 1) = 0 :: labelList A :=
      labels_reach_one A
    rw [← hlabels] at hphys ⊢
    exact Band5Onset.survivor_bound hkey' hphys

/-- The preliminary scan or the stored dual bounds any physical solution for a checked slice. -/
theorem sum_le_of_checked_slice {d b : ℕ} [NeZero d] {A : Finset (ZMod d)} {r : ZMod d}
    {a : ℝ} {m z : ℕ → ℝ} (hA : Support d 3 A) (hr : r ∈ A)
    (hmiss : ¬ WordSum A 3 ((b : ZMod d) - (r + r)))
    (hcheck : Band5FastEnumeration.checkPrefix d b r.val [] = true)
    (hpre : PreliminaryCaps d b r.val (labelList A) (fun i => (massScale : ℝ) * m i))
    (hphys : Band5Onset.Physical d b r.val (0 :: labelList A) a m z) :
    ((0 :: labelList A).map m).sum ≤ (d : ℝ) / 42 :=
  sum_le_of_preliminary_or_key
    (Band5FastEnumeration.passes_or_has_certificate_fast hA hr hmiss hcheck) hpre hphys

end Erdos361.Certificates.LowBandsDense.Band5ShiftedScan
