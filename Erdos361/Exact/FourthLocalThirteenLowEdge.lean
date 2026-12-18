module

public import Erdos361.Exact.FifthThirteenEdgeLabels
import Erdos361.Exact.CriticalMultiples
import all Erdos361.Exact.FinalRampEdge
import Erdos361.Exact.FinalRampEdgeCosts
import Erdos361.Exact.FinalRampEdgeSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Label thresholds modulo thirteen in the fourth band

Four choices from three nonzero residue classes would already reach
label twelve, so at most two classes have twelve terms. For two
classes the larger threshold is at least twice the basic step up
to a small error. The count then forces twelve terms close enough
to the first threshold to control all terms at either cutoff.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fourth_thirteen_near {v x : ℕ} {A B : Finset ℕ}
    (hp : ¬ 13 ∣ 12 * v)
    (hforbid : ∀ C ⊆ A, (∀ z ∈ C, ¬ 13 ∣ z) → (∑ z ∈ C, z) ≡ 12 * v [MOD 13] →
      (∑ z ∈ C, z) + v / 100000000 ≤ 12 * v → False)
    (hx : ¬ 13 ∣ x) (hc : 12 ≤ B.card) (hB : B ⊆ A)
    (hy : ∀ y ∈ B, y ≡ x [MOD 13] ∧ y ≤ v + v / 1000000) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ 12 → y ≡ j * v [MOD 13] → j * v ≤ y + v / 10 / 1000 := by
  have hprime : Nat.Prime 13 := by decide
  have hnon (z : ℕ) (hz : z ∈ B) : ¬ 13 ∣ z :=
    fun h => hx (((hy z hz).1.dvd_iff (dvd_refl _)).mp h)
  have hsum (C : Finset ℕ) (hC : C ⊆ B) : (∑ y ∈ C, y) ≤ C.card * (v + v / 1000000) := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul C (fun y => y) (v + v / 1000000)
      (fun y hyC => (hy y (hC hyC)).2)
  have hxv : x ≡ v [MOD 13] := by
    have h13 : ¬ 13 ∣ 12 * x := fun h => hx ((hprime.dvd_mul.mp h).resolve_left (by decide))
    obtain ⟨i, hi, him⟩ := fifth_thirteen_label h13 (12 * v)
    rcases hi.eq_or_lt with he | hlt
    · rw [he] at him
      exact Nat.ModEq.cancel_left_of_coprime (by decide) him.symm
    obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq (hi.trans hc)
    apply False.elim
    apply hforbid C (hC.trans hB) (fun z hz => hnon z (hC hz))
    · have h := final_ramp_sum (C := C) (fun z hz => (hy z (hC hz)).1)
      rw [hcard] at h
      exact h.trans him.symm
    · have hle := (hsum C hC).trans
        (Nat.mul_le_mul_right _ (show C.card ≤ 12 - 1 by omega))
      omega
  intro y hyA j hj hm
  by_contra! hlow
  have hjpos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, Nat.zero_mul] at hlow
    omega
  have hny : ¬ 13 ∣ y := by
    intro hd
    have h := hprime.dvd_mul.mp ((hm.dvd_iff (dvd_refl _)).mp hd)
    exact (Nat.not_dvd_of_pos_of_lt hjpos (by omega)) (h.resolve_right
      (fun h => hp (dvd_mul_of_dvd_right h 12)))
  have hsize := Finset.pred_card_le_card_erase (s := B) (a := y)
  obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq (show 12 - j ≤ (B.erase y).card by omega)
  have hCB := hC.trans (Finset.erase_subset _ _)
  have hnot : y ∉ C := fun h => (Finset.mem_erase.mp (hC h)).1 rfl
  have heq : j * v + C.card * v = 12 * v := by
    rw [← Nat.add_mul, show j + C.card = 12 by omega]
  apply hforbid (insert y C) (Finset.insert_subset hyA (hCB.trans hB))
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact hny
    · exact hnon z (hCB h)
  · rw [Finset.sum_insert hnot, ← heq]
    exact hm.add (final_ramp_sum fun z hz => (hy z (hCB hz)).1.trans hxv)
  · rw [Finset.sum_insert hnot]
    have hle := hsum C hCB
    rw [Nat.mul_add] at hle
    have := Nat.mul_le_mul_right (v / 1000000) (show C.card ≤ 11 by omega)
    omega

/-- The terms in the prefix force the lower edge of every label,
including labels that occur only in the reflected interval. -/
theorem fourth_local_thirteen_edge {v N : ℕ} {A C : Finset ℕ}
    (h13 : ¬ 13 ∣ 12 * v) (hl : 27 * v ≤ 10 * N) (hu : 10 * N ≤ 29 * v)
    (ha : Avoids A (12 * v)) (hh : 10 ^ 12 * ((multiplesInInterval N 13 \ A).card + 1) ≤ v)
    (hC : C ⊆ Finset.Icc 1 N) (hCA : C ⊆ A) (hs : 3 * N ≤ 13 * C.card + 3 * v + 300) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ 12 → y ≡ j * v [MOD 13] → j * v ≤ y + v / 10 / 1000 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hforbid : ∀ B ⊆ A, (∀ x ∈ B, ¬ 13 ∣ x) → (∑ x ∈ B, x) ≡ 12 * v [MOD 13] →
      (∑ x ∈ B, x) + v / 100000000 ≤ 12 * v → False := by
    intro B hB hd hmod hsum
    have hsub : B ⊆ A \ multiplesInInterval N 13 := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hB hx, ?_⟩
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hd x hx ⟨i, hi.symm⟩
    have hcost : 13 * (8 * (2 * ((multiplesInInterval N 13 \ A).card + 2 * 8) + 3)) ≤
        v / 100000000 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 100000000)).mpr
      linarith only [hh, Nat.zero_le (multiplesInInterval N 13 \ A).card]
    exact forbid_deficit_of_multiples (k := 8) (by decide) ha hsub hmod.dvd'
      (hcost.trans (by omega)) (by omega) (by omega)
  have hprefix (B : Finset ℕ) (hB : B ⊆ C) := hforbid B (hB.trans hCA)
  let R := finalRich 13 C
  let c (z : ZMod 13) := (finalOrderClass C z).card
  let f (z : ZMod 13) := N + 13 * 12 - 13 * c z
  have hz : (0 : ZMod 13) ∉ R := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hc (z) (h : z ∈ R) :
      12 ≤ ((finalOrderClass C z).filter fun x => x ≤ f z).card :=
    final_order_twelfth (Or.inr rfl) hC h
  have hmax (z) (h : z ∈ R) : f z ≤ N := by
    have hle : 12 ≤ c z := (Finset.mem_filter.mp h).2.2
    unfold f
    omega
  have hm : R.card ≤ 2 := by
    by_contra! h
    have := final_order_mixed hprefix hz hc (Finset.Subset.refl R) (Finset.Subset.refl R)
      hmax hmax 4 0 (by decide) (by decide) (by omega)
    omega
  by_contra hfail
  have hmin (z) (h : z ∈ R) : v + v / 1000000 < f z := by
    by_contra! hle
    apply hfail
    refine fourth_thirteen_near (x := z.val) h13 hforbid ?_ (hc z h) ?_ ?_
    · intro hd
      exact (Finset.mem_filter.mp h).2.1
        ((ZMod.natCast_zmod_val z).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
    · exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hCA)
    · intro y hy
      obtain ⟨hy, hyf⟩ := Finset.mem_filter.mp hy
      exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((Finset.mem_filter.mp hy).2.trans (ZMod.natCast_zmod_val z).symm), hyf.trans hle⟩
  have hsum : (∑ z ∈ R, f z) + 13 * (∑ z ∈ R, c z) = R.card * (N + 13 * 12) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro z h
    have hpos := hmin z h
    unfold f at *
    omega
  have htotal : 13 * C.card ≤ 13 * (∑ z ∈ R, c z) + N + 2000 :=
    final_order_total (Or.inr rfl) hC
  obtain ⟨t, ht, hrank⟩ := final_order_ranks R f
  rw [← ht] at hsum
  have h₁ (h : 1 ≤ R.card) : v + v / 1000000 < t 1 := by
    obtain ⟨S, hS, he, hb⟩ := hrank 1 le_rfl h
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact (hmin z (hS hz)).trans_le (hb z hz)
  have h₂ (h : 2 ≤ R.card) : 12 * v < 6 * t 2 + 0 * t 2 + v / 100000000 := by
    obtain ⟨S, hS, he, hb⟩ := hrank 2 (by decide) h
    exact final_order_mixed hprefix hz hc hS hS hb hb 6 0 (by decide) (by decide) (by omega)
  rcases show R.card = 0 ∨ R.card = 1 ∨ R.card = 2 by omega with h | h | h
  · rw [h, zero_mul] at hsum
    omega
  · have := h₁ (by omega)
    rw [h] at hsum
    norm_num [Finset.sum_range_succ] at hsum
    omega
  · have := h₁ (by omega)
    have := h₂ (by omega)
    rw [h] at hsum
    norm_num [Finset.sum_range_succ] at hsum
    omega

end Erdos361.Reciprocal
