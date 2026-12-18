module

public import Erdos361.ArcGridTrim
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace Erdos361

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- The members of a finite set with a given partition label. -/
def labelFiber (π : α → β) (A : Finset α) (i : β) : Finset α :=
  A.filter fun x => π x = i

/-- An equivariant permutation gives a bijection between the two cells. -/
theorem card_reflected_labelFiber (π : α → β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (hπ : ∀ x, π (r x) = s (π x)) (i : β) :
    (labelFiber π Finset.univ (s i)).card = (labelFiber π Finset.univ i).card := by
  classical
  have hmap : (labelFiber π Finset.univ i).map r.toEmbedding =
      labelFiber π Finset.univ (s i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hπ y).trans
        (congrArg s (Finset.mem_filter.mp hy).2)⟩
    · intro hx
      refine Finset.mem_map.mpr ⟨r.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        r.apply_symm_apply _⟩
      apply s.injective
      rw [← hπ, r.apply_symm_apply]
      exact (Finset.mem_filter.mp hx).2
  rw [← hmap, Finset.card_map]

/-- Disjointness from its reflection forces the combined occupancy of a pair
of cells to be at most the size of one cell. -/
theorem card_add_reflected_labelFiber_le (π : α → β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (hπ : ∀ x, π (r x) = s (π x)) (A : Finset α) (havoid : ∀ x ∈ A, r x ∉ A) (i : β) :
    (labelFiber π A i).card + (labelFiber π A (s i)).card ≤
      (labelFiber π Finset.univ i).card := by
  classical
  let reflected := (labelFiber π A i).map r.toEmbedding
  have hd : Disjoint reflected (labelFiber π A (s i)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.mp hx
    exact havoid y (Finset.mem_filter.mp hy').1 (Finset.mem_filter.mp hy).1
  have hsub : reflected ∪ labelFiber π A (s i) ⊆ labelFiber π Finset.univ (s i) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h
      exact (hπ y).trans (congrArg s (Finset.mem_filter.mp hy).2)
    · exact (Finset.mem_filter.mp h).2
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hd, Finset.card_map,
    card_reflected_labelFiber π r s hπ i] at hcard

/-- The residue classes of an avoiding set strictly between zero and the target
are disjoint from their negatives once the possible midpoint is removed. -/
theorem neg_not_mem_residues_of_avoids {n : ℕ} {A : Finset ℕ} (havoid : Avoids A n)
    (hrange : ∀ x ∈ A, 0 < x ∧ x < n) (hmid : ∀ x ∈ A, 2 * x ≠ n) :
    ∀ z ∈ A.image (fun x : ℕ => (x : ZMod n)), -z ∉ A.image (fun x : ℕ => (x : ZMod n)) := by
  intro z hz hneg
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hneg
  have hxrange := hrange x hx
  have hyrange := hrange y hy
  have hdiv : n ∣ x + y := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_add, hyx, add_neg_cancel])
  have hsum : x + y = n := Nat.eq_of_dvd_of_lt_two_mul (by omega) hdiv (by omega)
  have hne : x ≠ y := by
    intro heq
    exact hmid x hx (by omega)
  have hsub : {x, y} ⊆ A := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  exact havoid _ (Finset.mem_powerset.mpr hsub) (by simpa [hne] using hsum)

/-- An even grid removes the midpoint. The trimmed maximizer therefore gives
a negation-free subset of the cyclic group at the same cardinality cost. -/
theorem exists_grid_trimmed_residues (a : ℚ) {c : ℚ} (hc : c < 1) {D n : ℕ}
    (hD : 0 < D) (heven : 2 ∣ D) (hn : 0 < n) :
    ∃ A ⊆ Finset.Icc (⌊a * n⌋₊ + 1) ⌊c * n⌋₊, Avoids A n ∧ (∀ x ∈ A, ¬ n ∣ D * x) ∧
      let B := A.image fun x : ℕ => (x : ZMod n)
      (∀ z ∈ B, -z ∉ B) ∧ maximumSize c n ≤ B.card + ⌊a * n⌋₊ + D := by
  obtain ⟨A, hsub, hav, hedge, hcard⟩ := exists_grid_trimmed_avoiding a hc hD hn
  have hcap : ⌊c * n⌋₊ < n := by
    apply (Nat.floor_lt' hn.ne').mpr
    simpa using mul_lt_mul_of_pos_right hc (show (0 : ℚ) < n by exact_mod_cast hn)
  have hrange (x : ℕ) (hx : x ∈ A) : 0 < x ∧ x < n := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hsub hx)
    exact ⟨by omega, hu.trans_lt hcap⟩
  have hmid (x : ℕ) (hx : x ∈ A) (h : 2 * x = n) : False := by
    apply hedge x hx
    rw [← h]
    exact Nat.mul_dvd_mul_right heven x
  refine ⟨A, hsub, hav, hedge, neg_not_mem_residues_of_avoids hav hrange hmid, ?_⟩
  have hinj : (A : Set ℕ).InjOn (fun x : ℕ => (x : ZMod n)) := by
    intro x hx y hy hxy
    simpa [Nat.mod_eq_of_lt (hrange x hx).2, Nat.mod_eq_of_lt (hrange y hy).2] using
      (ZMod.natCast_eq_natCast_iff' x y n).mp hxy
  simpa only [Finset.card_image_of_injOn hinj] using hcard

end Erdos361
