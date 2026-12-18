module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker
public import Erdos361.Certificates.LowBandsDense.Sound
import Erdos361.Certificates.LowBandsDense.Band5Dividing.Data
import Erdos361.Certificates.LowBandsDense.Band5Dividing.Sound
import Erdos361.Certificates.LowBandsDense.Band5ScanCoverage

/-! # Certificate coverage for dividing orders twelve and sixteen -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

open LowBandsDense Band5ShiftedScan Kernel

/-- The support masks at one order and majority label. -/
private def caseMasks (d r : ℕ) : List ℕ :=
  keys.filterMap fun (o, c, mask) => if o == d && c == r then some mask else none

/-- Verify that every aperiodic support with a shifted omission has an entry. -/
private def covered (d : ℕ) : Bool :=
  (List.range d).all fun r =>
    let masks := caseMasks d r
    (shiftedCases d 0 r).all fun E => masks.contains (reach d E 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem covers_twelve : covered 12 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem covers_sixteen : covered 16 = true := by
  decide +kernel

/-- The dividing support has one of the checked certificate keys. -/
private theorem key_of_support {d : ℕ} [NeZero d] {A : Finset (ZMod d)} {r : ZMod d}
    (hd : d = 12 ∨ d = 16) (hA : Support d 3 A) (hr : r ∈ A)
    (hmiss : ¬ WordSum A 3 (-(r + r))) :
    (d, r.val, reach d (labelList A) 1) ∈ keys := by
  have hcheck : covered d = true := by
    rcases hd with rfl | rfl
    · exact covers_twelve
    · exact covers_sixteen
  have hE := mem_shiftedCases_of_support (b := 0) hA hr (by simpa using hmiss)
  have hrow := List.all_eq_true.mp hcheck _ (List.mem_range.mpr (ZMod.val_lt r))
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hrow _ hE)
  obtain ⟨⟨o, c, mask⟩, hmem, hk⟩ := List.mem_filterMap.mp hm
  change (if o == d && c == r.val then some mask else none) = some (reach d (labelList A) 1) at hk
  by_cases h : o = d ∧ c = r.val
  · obtain ⟨ho, hc⟩ := h
    subst o
    subst c
    have heq : mask = reach d (labelList A) 1 := by simpa using hk
    simpa only [heq] using hmem
  · simp [Bool.and_eq_true, beq_iff_eq, h] at hk

/-- The checked dividing comparison at the actual labels of a projected row. -/
theorem sum_le_of_support {d : ℕ} [NeZero d] {A : Finset (ZMod d)} {r : ZMod d}
    {a : ℝ} {m z : ℕ → ℝ} (hd : d = 12 ∨ d = 16)
    (hA : Support d 3 A) (hr : r ∈ A) (hmiss : ¬ WordSum A 3 (-(r + r)))
    (hp : Physical d r.val (0 :: labelList A) a m z) :
    ((0 :: labelList A).map m).sum ≤ (d : ℝ) / 42 := by
  have hm := key_of_support hd hA hr hmiss
  rw [← checkedKeys] at hm
  have hlabels : Band5Onset.labels d (reach d (labelList A) 1) = 0 :: labelList A :=
    labels_reach_one A
  rw [← hlabels] at hp ⊢
  exact bound_of_mem checkedEntries hm hp

end Erdos361.Certificates.Band5Dividing
