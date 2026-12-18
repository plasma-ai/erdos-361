module

public import Erdos361.Certificates.T6Order50.Data

/-! # Completeness of the order-50 core certificate in the two parity cases -/

@[expose] public section

namespace Erdos361.Certificates.T6Order50

/-- An increasing 9-set with doubled size 17 and target omitted occurs among the checked leaves. -/
theorem oddLeaf_complete (odd : List ℕ) (hlen : odd.length = 9) (hsort : odd.Pairwise (· < ·))
    (hbound : ∀ r ∈ odd, r < 25) (hcard : (doubledResidues odd.reverse).card = 17)
    (hmiss : (doubleBits odd.reverse).testBit 10 = false) : odd.reverse ∈ oddLeaves := by
  cases odd with
  | nil => simp at hlen
  | cons x xs =>
    rw [List.pairwise_cons] at hsort
    have hx := hbound x (by simp)
    have htail : xs.length = 8 := by simpa using hlen
    have hl (r : ℕ) (hr : r ∈ xs) : x + 1 ≤ r ∧ r < 25 :=
      ⟨hsort.1 r hr, hbound r (by simp [hr])⟩
    have hspace := length_bound xs (x + 1) (by omega) hsort.2 hl
    have hseed : x < 17 := by omega
    have hkeep : keep (doubleBits ((x :: xs).reverse)) = true :=
      (keep_iff _).mpr ⟨hmiss, hcard.le⟩
    simp only [List.reverse_cons] at hcard hkeep ⊢
    have hm := search_complete xs (x + 1) [x] hsort.2 hl hkeep hcard
    rw [htail, checkedSeed hseed] at hm
    exact List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hseed, hm⟩

/-- The certificate covers the aperiodic parity form after the odd doubling reduction. -/
theorem mem_cores_of_odd (odd : List ℕ) (hlen : odd.length = 9) (hsort : odd.Pairwise (· < ·))
    (hbound : ∀ r ∈ odd, r < 25) (hcard : (doubledResidues odd.reverse).card = 17)
    (hmiss : (doubleBits odd.reverse).testBit 10 = false)
    (htriple : OmitsTriple (lift (evenFromOdd odd.reverse) odd.reverse)) :
    lift (evenFromOdd odd.reverse) odd.reverse ∈ cores := by
  rw [← checkedCores]
  exact mem_survivingCores_of_odd (oddLeaf_complete odd hlen hsort hbound hcard hmiss) htriple

/-- The certificate covers the periodic parity form after reduction to full residue classes. -/
theorem mem_cores_of_periodic {z c a b : ℕ} (hz : 1 ≤ z ∧ z ≤ 4) (hc : 1 ≤ c ∧ c ≤ 4)
    (hab : a < b) (hb : b < 5)
    (htriple : OmitsTriple (lift (periodicEven (5 * z) c) (periodicOdd a b))) :
    lift (periodicEven (5 * z) c) (periodicOdd a b) ∈ cores := by
  rw [← checkedCores]
  exact mem_survivingCores_of_periodic oddLeaves (mem_periodicCandidates hz hc hab hb) htriple

end Erdos361.Certificates.T6Order50
