module

public import Erdos361.Exact.CriticalMultiples
import Erdos361.Exact.ElevenRampEdge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Forcing the second progression modulo eleven on the fifth band

For any nonmultiple we can reach the target residue by adjoining
at most nine other terms near n / 10. The prefix multiples fill the
remaining deficit unless all nine terms are needed and the original
term lies above half the prefix length.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A short initial segment of the second progression contains at
least ten chosen terms, even after accounting for all missing sites. -/
private theorem fifth_eleven_near {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hl : n / 6 + 1000 ≤ N)
    (hholes : 100000000 * (((multiplesInInterval N 11 ∪
      ((Finset.Ioc (n / 10) N).filter fun x => 11 ∣ x + n)) \ A).card + 1) ≤ n - 5 * N) :
    10 ≤ (A.filter fun x => 11 ∣ x + n ∧ x ≤ n / 10 + (n - 5 * N) / 1000).card := by
  let T := (Finset.Icc 1 ((n - 5 * N) / 11000)).image fun i => n / 10 + 11 * i
  let M := multiplesInInterval N 11 ∪ ((Finset.Ioc (n / 10) N).filter fun x => 11 ∣ x + n)
  have hcard : T.card = (n - 5 * N) / 11000 := by
    have hinj : Function.Injective (fun i : ℕ => n / 10 + 11 * i) := by
      intro i j h
      dsimp at h
      omega
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  have hT (x : ℕ) (hx : x ∈ T) : x ∈ M ∧ 11 ∣ x + n ∧ x ≤ n / 10 + (n - 5 * N) / 1000 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    have hdiv : 11 ∣ n / 10 + 11 * i + n := by omega
    exact ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hdiv⟩), hdiv, by omega⟩
  have hsub : T \ A ⊆ M \ A :=
    Finset.sdiff_subset_sdiff (fun x hx => (hT x hx).1) (Finset.Subset.refl _)
  have hle := Finset.card_le_card hsub
  have hsplit := Finset.card_sdiff_add_card_inter T A
  change 100000000 * ((M \ A).card + 1) ≤ n - 5 * N at hholes
  refine le_trans (show 10 ≤ (T ∩ A).card by omega) (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨hxT, hxA⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_filter.mpr ⟨hxA, (hT x hxT).2⟩

/-- The dense multiples forbid a deficit of even one thousandth of
the distance to the next reciprocal cutoff. -/
private theorem fifth_eleven_gap {n N : ℕ} {A B : Finset ℕ}
    (hl : n / 6 + 1000 ≤ N) (ha : Avoids A n)
    (hholes : 100000000 * (((multiplesInInterval N 11 ∪
      ((Finset.Ioc (n / 10) N).filter fun x => 11 ∣ x + n)) \ A).card + 1) ≤ n - 5 * N)
    (hB : B ⊆ A \ multiplesInInterval N 11)
    (hmod : 11 ∣ (∑ b ∈ B, b) + 10 * n) :
    n < (∑ b ∈ B, b) + (n - 5 * N) / 1000 := by
  have hsub : multiplesInInterval N 11 \ A ⊆ (multiplesInInterval N 11 ∪
      ((Finset.Ioc (n / 10) N).filter fun x => 11 ∣ x + n)) \ A :=
    Finset.sdiff_subset_sdiff Finset.subset_union_left (Finset.Subset.refl _)
  have hcost : 11 * (8 * (2 * ((multiplesInInterval N 11 \ A).card + 2 * 8) + 3)) ≤
      (n - 5 * N) / 1000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
    linarith only [hholes, Finset.card_le_card hsub,
      Nat.zero_le (multiplesInInterval N 11 \ A).card]
  by_contra! h
  apply forbid_deficit_of_multiples (k := 8) (by decide) ha hB
  · omega
  · exact hcost.trans (Nat.le_sub_of_add_le' h)
  · omega
  · omega

/-- All nonmultiples in the prefix have label one, and the sum of
any two such terms lies beyond the prefix. -/
theorem fifth_eleven_class {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hp : ¬ 11 ∣ n) (_hn : 100000000 ≤ n)
    (hl : n / 6 + 1000 ≤ N) (hu : 5 * N + 1000 ≤ n) (ha : Avoids A n)
    (hholes : 100000000 * (((multiplesInInterval N 11 ∪
      ((Finset.Ioc (n / 10) N).filter fun x => 11 ∣ x + n)) \ A).card + 1) ≤ n - 5 * N) :
    ∀ x ∈ A ∩ Finset.Icc 1 N, 11 ∣ x ∨ (11 ∣ x + n ∧ 19 * n ≤ 200 * x ∧ N < 2 * x) := by
  let T := A.filter fun x => 11 ∣ x + n ∧ x ≤ n / 10 + (n - 5 * N) / 1000
  have hnear : 10 ≤ T.card := fifth_eleven_near hd hl hholes
  intro x hx
  obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hx
  have hxN := (Finset.mem_Icc.mp hxI).2
  by_cases hx11 : 11 ∣ x
  · exact Or.inl hx11
  have h10 : 10 * (n / 10) = n := by omega
  obtain ⟨j, hj, hxj⟩ := eleven_label (v := n / 10) (by rwa [h10]) x
  have hjpos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, Nat.zero_mul] at hxj
    exact hx11 (Nat.modEq_zero_iff_dvd.mp hxj)
  have hdiv : 11 ∣ x + j * n := by
    apply ((hxj.add_right (j * n)).dvd_iff (dvd_refl 11)).mpr
    rw [← Nat.mul_add]
    exact dvd_mul_of_dvd_right (by omega) _
  have hpred := Finset.pred_card_le_card_erase (s := T) (a := x)
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq (show 10 - j ≤ (T.erase x).card by omega)
  have hDT := hD.trans (Finset.erase_subset _ _)
  have hnot : x ∉ D := fun h => (Finset.mem_erase.mp (hD h)).1 rfl
  have hB : insert x D ⊆ A \ multiplesInInterval N 11 := by
    intro y hy
    have h : y ∈ A ∧ ¬ 11 ∣ y := by
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact ⟨hxA, hx11⟩
      · obtain ⟨hyA, hy11, _⟩ := Finset.mem_filter.mp (hDT h)
        exact ⟨hyA, by omega⟩
    refine Finset.mem_sdiff.mpr ⟨h.1, fun hm => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact h.2 (dvd_mul_right _ _)
  have hs : 11 ∣ ∑ b ∈ D, (b + n) :=
    Finset.dvd_sum (fun b hb => (Finset.mem_filter.mp (hDT hb)).2.1)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
  have hmod : 11 ∣ (∑ b ∈ insert x D, b) + 10 * n := by
    have hmul : j * n + D.card * n = 10 * n := by
      rw [← Nat.add_mul, show j + D.card = 10 by omega]
    rw [Finset.sum_insert hnot, ← hmul, add_add_add_comm]
    exact dvd_add hdiv hs
  have hgap := fifth_eleven_gap hl ha hholes hB hmod
  rw [Finset.sum_insert hnot] at hgap
  have hsum : ∑ b ∈ D, b ≤ D.card * (n / 10 + (n - 5 * N) / 1000) := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul D (fun b => b)
      (n / 10 + (n - 5 * N) / 1000) (fun _ hb => (Finset.mem_filter.mp (hDT hb)).2.2)
  have he : j = 1 := by
    by_contra hne
    have := hsum.trans (Nat.mul_le_mul_right _ (show D.card ≤ 8 by omega))
    omega
  rw [he] at hdiv hcard
  rw [hcard] at hsum
  exact Or.inr ⟨by simpa using hdiv, by omega, by omega⟩

end Erdos361.Reciprocal
