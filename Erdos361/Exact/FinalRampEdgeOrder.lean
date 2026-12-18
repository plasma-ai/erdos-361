module

public import Erdos361.Exact.FinalRampEdge
import Erdos361.Exact.FinalRampEdgeCosts
import Erdos361.Exact.FinalRampEdgeSums

/-!
# Short representatives and lower edges at the final switches

Order the nonzero residue classes in a competitive prefix by the
upper bounds for their twelfth terms. The threshold sum forces
the first class to supply enough short terms for the edge bound.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A dense prefix with the requisite count controls every term of the full set. -/
theorem final_ramp_edge {r v N : ℕ} {A C : Finset ℕ}
    (hr : r = 10 ∨ r = 12) (hp : ¬ (r + 1) ∣ r * v)
    (hN : (r / 2 - 1) * v + v / 100 ≤ N) (ht : 2 * N + v / 100000000 ≤ r * v)
    (ha : Avoids A (r * v))
    (hh : 1000000000000 * ((multiplesInInterval N (r + 1) \ A).card + 1) ≤ v)
    (hC : C ⊆ Finset.Icc 1 N) (hCA : C ⊆ A)
    (hsize : (r / 2) * N ≤ (r + 1) * C.card + ((r / 2 - 1) * (r / 2) / 2) * v + 300) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ r → y ≡ j * v [MOD r + 1] → j * v ≤ y + v / 1000 := by
  have : Fact (Nat.Prime (r + 1)) := ⟨by rcases hr with rfl | rfl <;> decide⟩
  have hp' : r + 1 = 11 ∨ r + 1 = 13 := by omega
  have hlow : 3 * v ≤ N := by rcases hr with rfl | rfl <;> omega
  have hforbid (B : Finset ℕ) (hB : B ⊆ C) :=
    final_ramp_forbid hr hlow ha hh B (hB.trans hCA)
  let R := finalRich (r + 1) C
  let c (z : ZMod (r + 1)) := (finalOrderClass C z).card
  let f (z : ZMod (r + 1)) := N + (r + 1) * 12 - (r + 1) * c z
  have hz : (0 : ZMod (r + 1)) ∉ R := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hc (z) (h : z ∈ R) :
      12 ≤ ((finalOrderClass C z).filter fun x => x ≤ f z).card :=
    final_order_twelfth hp' hC h
  have hmax (z) (h : z ∈ R) : f z ≤ N := by
    have hle : 12 ≤ c z := (Finset.mem_filter.mp h).2.2
    have := Nat.mul_le_mul_left (r + 1) hle
    unfold f
    omega
  have hm : 2 * R.card < r := by
    by_contra! h
    have := final_order_mixed hforbid hz hc (Finset.Subset.refl R) (Finset.Subset.refl R)
      hmax hmax 2 0 (by decide) (by decide) (by omega)
    omega
  by_contra hfail
  have hmin (z) (h : z ∈ R) : v + v / 100000 < f z := by
    by_contra! hle
    apply hfail
    have hcard := hc z h
    refine final_ramp_edge_of_near (x := z.val) hr hp hlow ha hh ?_
      ((show r ≤ 12 by omega).trans hcard) ?_ ?_
    · intro hd
      exact (Finset.mem_filter.mp h).2.1
        ((ZMod.natCast_zmod_val z).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
    · exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hCA)
    · intro y hy
      obtain ⟨hy, hyf⟩ := Finset.mem_filter.mp hy
      exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((Finset.mem_filter.mp hy).2.trans (ZMod.natCast_zmod_val z).symm), hyf.trans hle⟩
  have hsum : (∑ z ∈ R, f z) + (r + 1) * (∑ z ∈ R, c z) = R.card * (N + (r + 1) * 12) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro z h
    have hpos := hmin z h
    unfold f at *
    omega
  obtain ⟨t, ht', hrank⟩ := final_order_ranks R f
  apply final_order_costs (m := R.card) (t := t) hr (by omega) hN hm
  · rw [ht']
    have htotal : (r + 1) * C.card ≤ (r + 1) * (∑ z ∈ R, c z) + N + 2000 :=
      final_order_total hp' hC
    rw [← hsum]
    rcases hr with rfl | rfl <;> omega
  · intro h
    obtain ⟨S, hS, he, hb⟩ := hrank 1 le_rfl h
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact (hmin z (hS hz)).trans_le (hb z hz)
  · intro i j a b hi hi' hj hj' hlo hhi hcost
    obtain ⟨S, hS, he, hb⟩ := hrank i hi hi'
    obtain ⟨T, hT, he', hb'⟩ := hrank j hj hj'
    apply final_order_mixed hforbid hz hc hS hT hb hb' a b hlo hhi
    rw [he, he']
    omega

end Erdos361.Reciprocal
