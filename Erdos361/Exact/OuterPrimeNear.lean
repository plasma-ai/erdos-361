module

public import Erdos361.Exact.OuterPrimeResidues
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Representatives close to the active threshold -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterPrime

variable {p n N t m a : ℕ} {C : Finset ℕ}

/-- At most p squared sites can lie in classes of size at most p. -/
private theorem few [NeZero p] {F : Finset ℕ} (hs : F ⊆ C)
    (hf : ∀ x ∈ F, (fiber C (x : ZMod p)).card ≤ p) : F.card ≤ p * p := by
  let T := F.image (fun x : ℕ => (x : ZMod p))
  have hsub : F ⊆ T.biUnion (fiber C) := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hx, Finset.mem_filter.mpr ⟨hs hx, rfl⟩⟩
  have hbound (v : ZMod p) (hv : v ∈ T) : (fiber C v).card ≤ p := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact hf x hx
  have hc := Finset.card_le_univ T
  rw [ZMod.card] at hc
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
  simpa only [smul_eq_mul] using
    (Finset.sum_le_card_nsmul T (fun v => (fiber C v).card) p hbound).trans
      (show T.card • p ≤ p * p by simpa only [smul_eq_mul] using Nat.mul_le_mul_right p hc)

def width (p : ℕ) : ℕ := p * (3 * (p * p))

theorem near (D : Data p n N t m a) (hroom : m + width p ≤ N)
    (hC : C ⊆ Finset.Icc 1 N) (hdiv : ∀ x ∈ C, ¬ p ∣ x)
    (hc : (N + n) / p - m ≤ C.card)
    (havoid : ∀ B ⊆ C, B.card ≤ t → ((∑ b ∈ B, b : ℕ) : ZMod p) ≠ n) :
    ∃ v : ZMod p, v ≠ 0 ∧ ∃ T ⊆ C, p ≤ T.card ∧
      ∀ x ∈ T, (x : ZMod p) = v ∧ x ≤ m + width p := by
  let : NeZero p := ⟨D.prime.ne_zero⟩
  have hp := D.prime.pos
  have ht := D.large
  have he := D.odd
  have hsq : p ≤ p * p := by nlinarith
  have hreach : m + 3 * (p * p) ≤ (N + n) / p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    unfold width at hroom
    nlinarith only [D.shift, hroom, Nat.zero_le (t * a)]
  have hnz (x : ℕ) (hx : x ∈ C) : (x : ZMod p) ≠ 0 :=
    fun h => hdiv x hx ((ZMod.natCast_eq_zero_iff _ _).mp h)
  obtain ⟨y, hy, hbig⟩ : ∃ y ∈ C, p < (fiber C (y : ZMod p)).card := by
    by_contra! h
    have := few (Finset.Subset.refl C) h
    omega
  let v := (y : ZMod p)
  let U := fiber C v
  have hsmall : (C \ U).card ≤ p * p := by
    apply few (p := p) (C := C) Finset.sdiff_subset
    intro x hx
    obtain ⟨hxC, hxU⟩ := Finset.mem_sdiff.mp hx
    by_contra! h
    exact hxU (Finset.mem_filter.mpr ⟨hxC, unique_fiber D havoid (hnz x hxC) (hnz y hy)
      (by omega) ((show t ≤ p by omega).trans hbig.le)⟩)
  let T := U.filter (· ≤ m + width p)
  let F := U.filter (fun x => ¬ x ≤ m + width p)
  refine ⟨v, hnz y hy, T, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_⟩
  · let r := (-(v + (n : ZMod p))).val
    have hr : r < p := ZMod.val_lt _
    have hF : F.card ≤ (N + (n + r)) / p - (m + 3 * (p * p)) := by
      apply tail_card
      intro x hx
      obtain ⟨hxU, hxlo⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxC, hxv⟩ := Finset.mem_filter.mp hxU
      refine ⟨(Finset.mem_Icc.mp (hC hxC)).2, ?_, ?_⟩
      · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add, hxv, ← add_assoc]
        unfold r
        rw [ZMod.natCast_zmod_val, add_neg_cancel]
      · rw [Nat.mul_add]
        unfold width at hxlo
        have := D.shift
        omega
    have hu : (N + (n + r)) / p < (N + n) / p + 2 := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      have := Nat.lt_mul_div_succ (N + n) hp
      nlinarith
    have hsplit : T.card + F.card = U.card := U.card_filter_add_card_filter_not _
    have hU : U ⊆ C := Finset.filter_subset _ _
    have := Finset.card_sdiff_of_subset hU
    omega
  · intro x hx
    obtain ⟨hxU, hxt⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_filter.mp hxU).2, hxt⟩

end Erdos361.Reciprocal.OuterPrime
