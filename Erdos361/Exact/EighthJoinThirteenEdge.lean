module

public import Erdos361.Exact.FinalRampEdge
import Erdos361.Exact.FinalRampEdgeCosts
import Erdos361.Exact.FinalRampEdgeSums
import Mathlib.Tactic.NormNum

/-!
# Lower edges of the ramp modulo thirteen near the two joins

The prefix has three or four active nonzero classes at the expected
thresholds. The class count and the ordered costs force twelve short
representatives in one class, which control the full set.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The sum of the first m ordered thresholds cannot be close to the
sum of their nominal heights unless the first is close to v. -/
private theorem eighth_join_thirteen_costs {v m : ℕ} {t : ℕ → ℕ}
    (hv : 1000000000000 ≤ v) (hm : 2 * m < 12)
    (hs : (∑ i ∈ Finset.range (m + 1), t i) ≤ m * (m + 1) / 2 * v + 3100)
    (hfirst : 1 ≤ m → v + v / 100000 < t 1)
    (hcost : ∀ i j a b : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
      1 ≤ a + b → a + b ≤ 12 → 12 ≤ a * i + b * j →
      12 * v < a * t i + b * t j + v / 100000000)
    (hpos : 1 ≤ m) : False := by
  have h1 := hfirst hpos
  by_cases hm1 : m = 1
  · subst m
    norm_num [Finset.sum_range_succ] at hs
    omega
  have h2 := hcost 2 2 6 0 (by decide) (by omega) (by decide) (by omega)
    (by decide) (by decide) (by decide)
  by_cases hm2 : m = 2
  · subst m
    norm_num [Finset.sum_range_succ] at hs
    omega
  have h3 := hcost 3 3 4 0 (by decide) (by omega) (by decide) (by omega)
    (by decide) (by decide) (by decide)
  by_cases hm3 : m = 3
  · subst m
    norm_num [Finset.sum_range_succ] at hs
    omega
  have h4 := hcost 4 4 3 0 (by decide) (by omega) (by decide) (by omega)
    (by decide) (by decide) (by decide)
  by_cases hm4 : m = 4
  · subst m
    norm_num [Finset.sum_range_succ] at hs
    omega
  have h5 := hcost 2 5 1 2 (by decide) (by omega) (by decide) (by omega)
    (by decide) (by decide) (by decide)
  rw [show m = 5 by omega] at hs
  norm_num [Finset.sum_range_succ] at hs
  omega

/-- The competitive count for l classes is at least the corresponding
linear count for any number m of occupied classes. -/
private theorem eighth_join_thirteen_room {v N m l : ℕ}
    (hv : 1000000000000 ≤ v) (hl : l = 3 ∨ l = 4)
    (hlo : l * v ≤ N) (hhi : N ≤ (l + 1) * v) (hm : 2 * m < 12)
    {T : ℕ} (hs : l * N + T ≤ m * (N + 156) + l * (l + 1) / 2 * v + 2300) :
    1 ≤ m ∧ T ≤ m * (m + 1) / 2 * v + 3100 := by
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hl with rfl | rfl <;>
    rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hlo hhi hs ⊢ <;> omega

/-- The threshold of each term of the full set follows from
a competitive prefix containing almost all multiples of thirteen. -/
theorem eighth_join_thirteen_edge {v N l : ℕ} {A C : Finset ℕ}
    (hp : ¬ 13 ∣ 12 * v) (hl : l = 3 ∨ l = 4)
    (hlo : l * v ≤ N) (hhi : N ≤ (l + 1) * v)
    (ha : Avoids A (12 * v))
    (hh : 1000000000000 * ((multiplesInInterval N 13 \ A).card + 1) ≤ v)
    (hC : C ⊆ Finset.Icc 1 N) (hCA : C ⊆ A)
    (hsize : (l + 1) * N ≤ 13 * C.card + l * (l + 1) / 2 * v + 300) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ 12 → y ≡ j * v [MOD 13] → j * v ≤ y + v / 1000 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hlow : 3 * v ≤ N := by rcases hl with rfl | rfl <;> omega
  have hforbid (B : Finset ℕ) (hB : B ⊆ C) :=
    final_ramp_forbid (Or.inr rfl : 12 = 10 ∨ 12 = 12) hlow ha hh B (hB.trans hCA)
  let R := finalRich 13 C
  let c (z : ZMod 13) := (finalOrderClass C z).card
  let f (z : ZMod 13) := N + 156 - 13 * c z
  have hz : (0 : ZMod 13) ∉ R := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hc (z) (h : z ∈ R) :
      12 ≤ ((finalOrderClass C z).filter fun x => x ≤ f z).card :=
    final_order_twelfth (Or.inr rfl) hC h
  have hmax (z) (h : z ∈ R) : f z ≤ N := by
    have hle : 12 ≤ c z := (Finset.mem_filter.mp h).2.2
    unfold f
    omega
  have hm : 2 * R.card < 12 := by
    by_contra! h
    have := final_order_mixed (p := 13) hforbid hz hc (Finset.Subset.refl R)
      (Finset.Subset.refl R) hmax hmax 2 0 (by decide) (by decide) (by omega)
    rcases hl with rfl | rfl <;> omega
  by_contra hfail
  have hmin (z) (h : z ∈ R) : v + v / 100000 < f z := by
    by_contra! hle
    apply hfail
    have hcard := hc z h
    refine final_ramp_edge_of_near (x := z.val) (Or.inr rfl) hp hlow ha hh ?_ hcard ?_ ?_
    · intro hd
      exact (Finset.mem_filter.mp h).2.1
        ((ZMod.natCast_zmod_val z).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
    · exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hCA)
    · intro y hy
      obtain ⟨hy, hyf⟩ := Finset.mem_filter.mp hy
      exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((Finset.mem_filter.mp hy).2.trans (ZMod.natCast_zmod_val z).symm), hyf.trans hle⟩
  have hsum : (∑ z ∈ R, f z) + 13 * (∑ z ∈ R, c z) = R.card * (N + 156) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro z h
    have hpos := hmin z h
    unfold f at *
    omega
  obtain ⟨t, ht, hrank⟩ := final_order_ranks R f
  have hv : 1000000000000 ≤ v := by omega
  obtain ⟨hpos, htop⟩ := eighth_join_thirteen_room (T := ∑ i ∈ Finset.range (R.card + 1), t i)
    hv hl hlo hhi hm (by
      have htotal : 13 * C.card ≤ 13 * (∑ z ∈ R, c z) + N + 2000 :=
        final_order_total (Or.inr rfl) hC
      rw [ht, ← hsum]
      rw [Nat.add_mul, one_mul] at hsize
      omega)
  refine eighth_join_thirteen_costs hv hm htop ?_ ?_ hpos
  · intro h
    obtain ⟨S, hS, he, hb⟩ := hrank 1 le_rfl h
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact (hmin z (hS hz)).trans_le (hb z hz)
  · intro i j a b hi hi' hj hj' hlo hhi hcost
    obtain ⟨S, hS, he, hb⟩ := hrank i hi hi'
    obtain ⟨T, hT, he', hb'⟩ := hrank j hj hj'
    apply final_order_mixed (p := 13) hforbid hz hc hS hT hb hb' a b hlo hhi
    rw [he, he']
    omega

end Erdos361.Reciprocal
