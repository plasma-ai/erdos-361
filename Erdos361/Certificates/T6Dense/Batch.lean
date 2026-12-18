module

public import Erdos361.Certificates.T6Dense.Sparse

/-! # Batches of dense levels above consecutive pairs of starting labels -/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

/-- Check the levels in succession, growing each level just once. -/
def sparseBatchOK (d b : ℕ) (height : NQ) : List (List ℕ) → List (List Cert) → Bool
  | level, [] => level.isEmpty
  | level, records :: rest =>
    sparseOK d b height level records && sparseBatchOK d b height (Kernel.grow d b level) rest

/-- One step of growth can be taken at the initial level. -/
theorem levelsFrom_shift (d b : ℕ) (roots : List (List ℕ)) (k : ℕ) :
    levelsFrom d b (Kernel.grow d b roots) k = levelsFrom d b roots (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [levelsFrom, levelsFrom, ih]

/-- A checked batch certifies all levels. Once the records end, the support levels are empty. -/
theorem sparseBatchOK_levels {d b : ℕ} {height : NQ} {roots : List (List ℕ)}
    {records : List (List Cert)} (h : sparseBatchOK d b height roots records = true) (k : ℕ) :
    sparseOK d b height (levelsFrom d b roots k) (records[k]?.getD []) = true := by
  induction records generalizing roots k with
  | nil =>
    have hnil : roots = [] := List.isEmpty_iff.mp h
    rw [levelsFrom_empty (k := 0) hnil (Nat.zero_le k)]
    simp [sparseOK]
  | cons first rest ih =>
    rw [sparseBatchOK, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k => simpa only [levelsFrom_shift, List.getElem?_cons_succ] using ih h.2 k

/-- A consecutive block of the admissible pairs with two nonzero labels. -/
structure SeedBlock where
  /-- Starting index of the block in the pair census. -/
  start : ℕ
  /-- Number of pairs in the block. -/
  size : ℕ

/-- The root supports of a block. -/
def SeedBlock.roots (c : SeedBlock) (d b : ℕ) : List (List ℕ) :=
  ((levelsFrom d b [[]] 2).drop c.start).take c.size

private theorem width_of_sparse_member {d b : ℕ} {height : NQ}
    (hheight : height.val = 1 - conductor d)
    {level : List (List ℕ)} {records : List Cert} (hcheck : sparseOK d b height level records = true)
    {E : Finset ℕ} (hmem : E.sort (· ≤ ·) ∈ level)
    (hex : ¬Exceptional d E) {w : ℕ → ℝ} (hw : WidthsHold d b E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ d * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  obtain ⟨c, hc, hok⟩ := sparseOK_covers hcheck hmem
  have h := certOK_sound hheight hok hc.symm hex hw (o := deepObjective d) (by simp)
  simpa [deepObjective, Kernel.val_anchor, NQ.val_nsmul, NQ.val_ofFrac, benchmark] using h

/-- Checked blocks covering the two-label level, and the checks of levels zero and one,
cover every admissible support of the given order and target. -/
theorem anchor_width_of_blocks {d b : ℕ} {height : NQ} (hheight : height.val = 1 - conductor d)
    (blocks : List SeedBlock)
    (hcover : blocks.flatMap (fun c => c.roots d b) = levelsFrom d b [[]] 2)
    (hzero : sparseOK d b height (levelsFrom d b [[]] 0) [] = true)
    (hone : sparseOK d b height (levelsFrom d b [[]] 1) [] = true)
    (hchecked : ∀ c ∈ blocks, ∃ records, sparseBatchOK d b height (c.roots d b) records = true)
    {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E)
    (hex : ¬Exceptional d E) {w : ℕ → ℝ} (hw : WidthsHold d b E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ d * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  have hfull := mem_levels (levelsFrom d b [[]]) rfl (fun _ => rfl) (E.sort (· ≤ ·))
    (sort_pairwise E)
    (fun x hx => Finset.mem_Ioo.mp (hE (Finset.mem_sort _ |>.mp hx)))
    (fun x hx y hy z hz => hadm x (by simpa [Finset.mem_sort] using hx)
      y (by simpa [Finset.mem_sort] using hy) z (by simpa [Finset.mem_sort] using hz))
  cases hsplit : E.sort (· ≤ ·) with
  | nil => exact width_of_sparse_member hheight hzero (hsplit.symm ▸ hfull) hex hw
  | cons x tail =>
    cases tail with
    | nil => exact width_of_sparse_member hheight hone (hsplit.symm ▸ hfull) hex hw
    | cons y rest =>
      have hbase : [x, y] ∈ levelsFrom d b [[]] 2 := by
        have hpair : ∀ z ∈ 0 :: [x, y], z ∈ insert 0 E := by
          intro z hz
          have hsub : z ∈ 0 :: (E.sort (· ≤ ·)) := by rw [hsplit]; simp at hz ⊢; tauto
          simpa [Finset.mem_sort] using hsub
        have hxy := (List.pairwise_cons.mp (hsplit ▸ sort_pairwise E)).1 y (by simp)
        have hmem := mem_levelsFrom (List.mem_singleton.mpr (rfl : ([] : List ℕ) = [])) [x, y]
          (by simpa [List.pairwise_cons] using hxy)
          (fun z hz => by
            apply Finset.mem_Ioo.mp
            apply hE
            rw [← Finset.mem_sort (· ≤ ·), hsplit]
            simp at hz ⊢
            tauto)
          (fun p hp q hq r hr => hadm p (hpair p hp) q (hpair q hq) r (hpair r hr))
        exact hmem
      rw [← hcover, List.mem_flatMap] at hbase
      obtain ⟨c, hc, hroot⟩ := hbase
      obtain ⟨records, hok⟩ := hchecked c hc
      exact anchor_width_of_sparse hheight (sparseBatchOK_levels hok) hE hadm hex hw
        hroot hsplit

end Erdos361.Certificates.T6Dense
