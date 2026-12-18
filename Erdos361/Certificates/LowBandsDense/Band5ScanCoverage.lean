module

public import Erdos361.Certificates.LowBandsDense.Band5ShiftedScan
public import Erdos361.Certificates.LowBandsDense.Band5Onset.Keys
import Mathlib.Data.List.Sort

/-! # Connecting shifted support enumeration to the recorded onset cases -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5ShiftedScan

open Kernel

/-- Every support left by the preliminary scan has a recorded onset certificate. -/
def coveredAt (d b r : ℕ) : Bool :=
  (uncoveredMasks d b r).all fun mask => (Band5Onset.survivorMasks d b r).contains mask

/-- Reading the support mask in order recovers its zero label and its list of positive labels. -/
theorem labels_reach_one {d : ℕ} [NeZero d] (A : Finset (ZMod d)) :
    ((List.range d).filter fun i => (reach d (labelList A) 1).testBit i) = 0 :: labelList A := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hE : ∀ i ∈ labelList A, i < d := fun _ h => (labelList_range h).2
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    (List.pairwise_lt_range.filter _) (List.pairwise_cons.mpr
      ⟨fun _ h => (labelList_range h).1, labelList_pairwise A⟩)
  intro i
  constructor
  · intro hi
    obtain ⟨-, hbit⟩ := List.mem_filter.mp hi
    obtain ⟨-, W, hlen, hW, hsum⟩ := (testBit_reach hd hE 1 i).mp hbit
    cases W with
    | nil =>
      have hi0 : i = 0 := by simpa using hsum.symm
      subst i
      exact List.mem_cons_self
    | cons j W =>
      have hnil : W = [] := by simpa using hlen
      subst W
      have hj := hW j List.mem_cons_self
      have hji : j = i := by simpa [Nat.mod_eq_of_lt (hE j hj)] using hsum
      exact List.mem_cons_of_mem 0 (hji ▸ hj)
  · intro hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr hd, (testBit_reach hd hE 1 0).mpr
        ⟨hd, [], by simp, by simp, by simp⟩⟩
    · have hid := hE i hi
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hid, (testBit_reach hd hE 1 i).mpr
        ⟨hid, [i], by simp, ?_, by simp [Nat.mod_eq_of_lt hid]⟩⟩
      intro j hj
      exact List.mem_singleton.mp hj ▸ hi

/-- A checked slice covers any physical support that survives its preliminary test. -/
theorem passes_or_has_certificate {d b : ℕ} [NeZero d] {A : Finset (ZMod d)} {r : ZMod d}
    (hA : Support d 3 A) (hr : r ∈ A) (hmiss : ¬ WordSum A 3 ((b : ZMod d) - (r + r)))
    (hcheck : coveredAt d b r.val = true) :
    passesPreliminary d b r.val (labelList A) = true ∨
      reach d (labelList A) 1 ∈ Band5Onset.survivorMasks d b r.val :=
  (passes_or_mem_uncovered hA hr hmiss).imp_right fun hm =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hcheck _ hm)

end Erdos361.Certificates.LowBandsDense.Band5ShiftedScan
