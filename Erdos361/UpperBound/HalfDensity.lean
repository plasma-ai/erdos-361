module

public import Erdos361.UpperBound.Reflection

/-! # A finite half-density bound for omitted sums -/

@[expose] public section

namespace Erdos361

/-- If an additive submonoid omits the next integer, it can occupy at most
half the positive integers through the current endpoint. -/
private theorem half_prefix_of_omits_succ (S : AddSubmonoid ℕ) {k : ℕ}
    (hmiss : k+1 ∉ S) : by
    classical
    exact 2 * ((Finset.Icc 1 k).filter (· ∈ S)).card ≤ k := by
  classical
  have hp := unpaired_prefix_count_le (S : Set ℕ) (n := k+1) (E := k) (by omega) (by omega)
    (fun x _ hx hxS hyS => hmiss (show k+1 ∈ S by
      simpa only [Nat.add_sub_of_le hx.le] using S.add_mem hxS hyS))
  have hbound : ((Finset.Icc 1 k).filter (· ∈ S)).card ≤ k - (k+1)/2 := by
    simpa [show k + 1 - k - 1 = 0 by omega] using hp
  omega

/-- Once a submonoid occupies strictly more than half a positive prefix, it
contains every integer past that prefix. -/
private theorem mem_of_half_lt_prefix (S : AddSubmonoid ℕ) {E n : ℕ} (hn : E < n) :
    by
      classical
      exact E < 2 * ((Finset.Icc 1 E).filter (· ∈ S)).card → n ∈ S := by
  classical
  intro hE
  have dense : ∀ k ≥ E, k < 2 * ((Finset.Icc 1 k).filter (· ∈ S)).card := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hE
    | succ k hk ih =>
      have hnext : k+1 ∈ S := by
        by_contra hmiss
        have := half_prefix_of_omits_succ S hmiss
        omega
      have hset : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.filter_insert]
      simp [hnext, Finset.mem_Icc]
      omega
  by_contra hmiss
  have hd := dense (n-1) (by omega)
  have hm := half_prefix_of_omits_succ S (k := n-1)
    (by simpa only [show n-1+1 = n by omega] using hmiss)
  omega

/-- Every repetition-avoiding set occupies at most half of each positive prefix
whose endpoint is smaller than its omitted target. -/
theorem repetitionMaximum_le_half_of_lt {E n : ℕ} (hE : E < n) :
    2 * repetitionMaximum E n ≤ E := by
  classical
  suffices bound : repetitionMaximum E n ≤ E / 2 by omega
  apply Finset.sup_le
  intro A hmem
  obtain ⟨hsub, hn⟩ := Finset.mem_filter.mp hmem
  let S := AddSubmonoid.closure (A : Set ℕ)
  have hcard : A.card ≤ ((Finset.Icc 1 E).filter (· ∈ S)).card :=
    Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mp hsub hx, AddSubmonoid.subset_closure hx⟩)
  by_contra! hwrong
  exact hn (mem_of_half_lt_prefix S hE (by omega))

/-- In particular, a cutoff at or below half the target has density at most one half. -/
theorem repetitionMaximum_le_half {E n : ℕ} (hE : 2 * E ≤ n) :
    2 * repetitionMaximum E n ≤ E := by
  by_cases h : E < n
  · exact repetitionMaximum_le_half_of_lt h
  · have he : E = 0 := by omega
    have hn : n = 0 := by omega
    subst E n
    simp [repetitionMaximum]

end Erdos361
