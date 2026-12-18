module

public import Erdos361.Reciprocal.Definitions
import all Erdos361.Exact.ThirdGap
import Erdos361.Exact.RestrictedSum
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The reflected bound up to seven tenths

A dense prefix forces two gaps. With a margin b determined by the
number of missing sites, small terms are at most n/10 - b and
middle terms are at least n/4 - b. At most one small term exceeds
n/20, so trimming by the number of small terms leaves a middle
interval reaching n/4 + 3b. The gap from 2n/5 through n/2 - b
separates shifted and unshifted pair indices.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem third_extend_gaps {n N b : ℕ} {A : Finset ℕ}
    (hnpos : 1000000 ≤ n) (hl : 3 * n + 50 * b ≤ 10 * N) (hr : 3 * N ≤ n)
    (ha : Avoids A n) (hb : b = 10 * ((Finset.Ioc (n / 4) N \ A).card + 3)) :
    (∀ y ∈ A, 10 * (y + b) ≤ n ∨ n ≤ 4 * (y + b)) ∧
    (∀ y ∈ A, 5 * y < 2 * n ∨ n < 2 * (y + b)) ∧
    (A.filter (fun y => 10 * (y + b) ≤ n)).card ≤ n / 20 + 2 := by
  have hH : (Finset.Ioc (n / 4) N \ A).card = N - n / 4 -
      (A ∩ Finset.Ioc (n / 4) N).card := by
    have h := Finset.card_sdiff_add_card_inter (Finset.Ioc (n / 4) N) A
    rw [Finset.inter_comm, Nat.card_Ioc] at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    by_contra! h
    exact third_gap_exclude ha hy (by rw [Finset.mem_Ioc]; omega) hH
      (by decide : 2 ≤ 3) (by omega) (by omega)
  · intro y hy
    by_contra! h
    exact third_gap_exclude ha hy (by rw [Finset.mem_Ioc]; omega) hH
      (by decide : 2 ≤ 2) (by omega) (by omega)

  · -- Two larger small terms can be completed by three dense terms.
    let F := A.filter (fun y => n < 20 * y ∧ 10 * (y + b) ≤ n)
    have hF : F.card ≤ 1 := by
      by_contra! h
      obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h
      obtain ⟨hxA, hx₁, hx₂⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, hy₁, hy₂⟩ := Finset.mem_filter.mp hy
      obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum (s := n - (x + y))
        (by decide : 2 ≤ 3) hH (by omega) (by omega)
      have hgt (z : ℕ) (hz : z ∈ S) := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (hS hz)).2).1
      have hd : Disjoint ({x, y} : Finset ℕ) S := by
        refine Finset.disjoint_left.mpr fun z hz hz' => ?_
        have := hgt z hz'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        omega
      apply ha ({x, y} ∪ S) (Finset.mem_powerset.mpr (Finset.union_subset
        (Finset.insert_subset hxA (Finset.singleton_subset_iff.mpr hyA))
        (hS.trans Finset.inter_subset_left)))
      rw [Finset.sum_union hd, Finset.sum_pair hne, hsum]
      omega
    have hsub : A.filter (fun y => 10 * (y + b) ≤ n) ⊆ Finset.Icc 0 (n / 20) ∪ F := by
      intro y hy
      obtain ⟨hyA, hy⟩ := Finset.mem_filter.mp hy
      by_cases h : n < 20 * y
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyA, h, hy⟩)
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc] at h
    omega

/-- With the midpoint present, two middle terms suffice for the
remaining half. Otherwise use four terms for the full target. -/
private theorem third_extend_middle {n V b : ℕ} {A C : Finset ℕ}
    (hn : 6 ∣ n) (hb : 1 ≤ b) (hv : n + 12 * b ≤ 4 * V) (hv' : 3 * V ≤ n)
    (ha : Avoids A n) (hC : C ⊆ A) (hcv : C ⊆ Finset.Icc 1 V)
    (hlo : ∀ y ∈ C, n ≤ 4 * (y + b)) :
    C.card + (if n / 2 ∈ A then 1 else 0) + n / 2 ≤ V + n / 4 + 2 := by
  by_contra! h
  split at h
  · rename_i hmid
    obtain ⟨x, hx, y, hy, hne, hs⟩ := exists_distinct_pair (s := n / 2) hcv
      (by omega) (by omega) (fun y hy => by have := hlo y hy; omega)
    have hxV := (Finset.mem_Icc.mp (hcv hx)).2
    have hyV := (Finset.mem_Icc.mp (hcv hy)).2
    apply ha {n / 2, x, y} (Finset.mem_powerset.mpr (Finset.insert_subset hmid
      (Finset.insert_subset (hC hx) (Finset.singleton_subset_iff.mpr (hC hy)))))
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.sum_pair hne, hs]
    omega
  · have hupper (B : Finset ℕ) (hB : B ⊆ C) (hc : B.card = 4 - 1) :
        n ≤ V + ∑ y ∈ B, y := by
      have hle := Finset.sum_le_sum (s := B) (f := fun _ => n) (g := fun y => 4 * y + 4 * b)
        (fun y hy => by simpa only [Nat.mul_add] using hlo y (hB hy))
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        ← Finset.mul_sum, hc] at hle
      omega
    obtain ⟨B, hB, _, hs⟩ := exists_restricted_sum (s := n) (j := 4) hcv
      (by decide) (by omega) (by omega) hupper
    exact ha B (Finset.mem_powerset.mpr (hB.trans hC)) hs

/-- The lower members below the second gap move by x. A collision
with an upper member would give a forbidden pair or triple. -/
private theorem third_extend_top {A T : Finset ℕ} {n M N x b : ℕ}
    (hn : 6 ∣ n) (hnpos : 1000000 ≤ n) (hN : N = n - M - 1) (hM : M < n)
    (hl : 3 * n + 50 * b ≤ 10 * N) (hr : 3 * N ≤ n) (ha : Avoids A n)
    (hx : x = 0 ∨ x ∈ A) (hsmall : 10 * (x + b) ≤ n)
    (hT : T ⊆ A) (hbound : ∀ y ∈ T, N - x < y ∧ y ≤ M ∧ y ≠ n / 2)
    (hgap : ∀ y ∈ A, 5 * y < 2 * n ∨ n < 2 * (y + b)) :
    T.card + N + 1 ≤ n / 2 := by
  let slot (y : ℕ) := if 5 * y < 2 * n then y + x else min y (n - y)
  have hmaps : Set.MapsTo slot T (Finset.Ioo N (n / 2)) := by
    intro y hy
    have hb := hbound y hy
    have hg := hgap y (hT hy)
    change slot y ∈ Finset.Ioo _ _
    rw [Finset.mem_Ioo]
    unfold slot
    split <;> omega
  have hinj : (T : Set ℕ).InjOn slot := by
    intro y hy z hz he
    by_contra hne
    have hb := hbound y hy
    have hb' := hbound z hz
    have hg := hgap y (hT hy)
    have hg' := hgap z (hT hz)
    have hp : {y, z} ⊆ A := Finset.insert_subset (hT hy) (Finset.singleton_subset_iff.mpr (hT hz))
    have hpair := ha {y, z} (Finset.mem_powerset.mpr hp)
    rw [Finset.sum_pair hne] at hpair
    have hsum : x + (y + z) = n := by
      unfold slot at he
      split_ifs at he <;> omega
    rcases hx with h | h
    · omega
    · apply ha (insert x {y, z}) (Finset.mem_powerset.mpr (Finset.insert_subset h hp))
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair hne, hsum]
  have h := Finset.card_le_card_of_injOn slot hmaps hinj
  rw [Nat.card_Ioo] at h
  omega

/-- For every limiting ratio strictly above three tenths, sublinear loss
in the prefix eventually satisfies the required margin. -/
theorem third_interval_upper {n M N : ℕ} {A : Finset ℕ} (hn : 6 ∣ n)
    (hnpos : 1000000 ≤ n) (hN : N = n - M - 1) (hM : M < n)
    (hl : 3 * n + 500 * (Finset.Ioc (n / 4) N \ A).card + 1500 ≤ 10 * N)
    (hr : 3 * N ≤ n) (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A n) :
    A.card ≤ n / 4 + 1 := by
  classical
  let b := 10 * ((Finset.Ioc (n / 4) N \ A).card + 3)
  have hb : 3 * n + 50 * b ≤ 10 * N := by
    unfold b
    rw [← Nat.mul_assoc, Nat.mul_add, ← add_assoc]
    exact hl
  clear hl
  have hb₀ : 30 ≤ b := by unfold b; omega
  obtain ⟨hlo, hgap, hcount⟩ := third_extend_gaps hnpos hb hr ha rfl
  clear_value b
  let E := A.filter (fun y => 10 * (y + b) ≤ n)
  let D := A.filter (fun y => ¬ 10 * (y + b) ≤ n)
  have hsplit : E.card + D.card = A.card := A.card_filter_add_card_filter_not _
  have hDA : D ⊆ A := Finset.filter_subset _ _
  obtain ⟨x, hx, hsmall, he⟩ :
      ∃ x, (x = 0 ∨ x ∈ A) ∧ 10 * (x + b) ≤ n ∧ E.card ≤ x := by
    by_cases h : E.Nonempty
    · have hx := Finset.mem_filter.mp (Finset.max'_mem E h)
      refine ⟨E.max' h, Or.inr hx.1, hx.2, ?_⟩
      have hsub : E ⊆ Finset.Icc 1 (E.max' h) := fun y hy =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hy).1)).1,
          Finset.le_max' _ y hy⟩
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    · exact ⟨0, Or.inl rfl, by omega, by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩
  change E.card ≤ n / 20 + 2 at hcount
  let V := N - E.card
  let C := D.filter (· ≤ V)
  let T := D.filter (fun y => ¬ y ≤ V)
  have hsplit' : C.card + T.card = D.card := D.card_filter_add_card_filter_not _
  have hCA : C ⊆ A := (Finset.filter_subset _ _).trans hDA
  have hTA : T ⊆ A := (Finset.filter_subset _ _).trans hDA
  have hcv : C ⊆ Finset.Icc 1 V := fun y hy =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA (hCA hy))).1, (Finset.mem_filter.mp hy).2⟩
  have hmiddle := third_extend_middle (b := b) hn (by omega)
    (by unfold V; omega) (by unfold V; omega) ha hCA hcv (fun y hy => (hlo y (hCA hy)).resolve_left
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2)
  have hbound (y : ℕ) (hy : y ∈ T.erase (n / 2)) : N - x < y ∧ y ≤ M ∧ y ≠ n / 2 := by
    obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hy
    have h := lt_of_not_ge (Finset.mem_filter.mp ht).2
    unfold V at h
    exact ⟨by omega, (Finset.mem_Icc.mp (hA (hTA ht))).2, hne⟩
  have htop := third_extend_top hn hnpos hN hM hb hr ha hx hsmall
    ((Finset.erase_subset _ _).trans hTA) hbound hgap
  by_cases hmid : n / 2 ∈ A
  · rw [ite_eq_left hmid] at hmiddle
    have := Finset.pred_card_le_card_erase (s := T) (a := n / 2)
    unfold V at hmiddle
    omega
  · rw [ite_eq_right hmid] at hmiddle
    rw [Finset.erase_eq_of_notMem (fun h => hmid (hTA h))] at htop
    unfold V at hmiddle
    omega

/-- The dense prefix bound includes both roundings at eleven thirty-sixths. -/
theorem eleven_extend_upper {n M N : ℕ} {A : Finset ℕ} (hn : 6 ∣ n)
    (hnpos : 1000000 ≤ n) (hN : N = n - M - 1) (hM : M < n)
    (hl : 305 * n ≤ 1000 * N) (hr : 3 * N ≤ n) (hA : A ⊆ Finset.Icc 1 M)
    (ha : Avoids A n) (hh : 100000 * (Finset.Ioc (n / 4) N \ A).card ≤ n) :
    A.card ≤ n / 4 + 1 := by
  exact third_interval_upper hn hnpos hN hM (by omega) hr hA ha

/-- The dense prefix bound includes both roundings at nineteen sixtieths. -/
theorem third_join_upper {n M N : ℕ} {A : Finset ℕ} (hn : 6 ∣ n)
    (hnpos : 1000000 ≤ n) (hN : N = n - M - 1) (hM : M < n)
    (hl : 3165 * n ≤ 10000 * N) (hr : 3 * N ≤ n) (hA : A ⊆ Finset.Icc 1 M)
    (ha : Avoids A n) (hh : 100000 * (Finset.Ioc (n / 4) N \ A).card ≤ n) :
    A.card ≤ n / 4 + 1 := by
  exact eleven_extend_upper hn hnpos hN hM (by omega) hr hA ha hh

/-- A dense prefix supplies a finite upper bound at the reflected endpoint. -/
theorem third_extend_upper {n M N : ℕ} {A : Finset ℕ} (hn : 6 ∣ n)
    (hnpos : 1000000 ≤ n) (hN : N = n - M - 1) (hM : M < n)
    (hl : 19 * n ≤ 60 * N) (hr : 3 * N ≤ n) (hA : A ⊆ Finset.Icc 1 M)
    (ha : Avoids A n) (hh : 100000 * (Finset.Ioc (n / 4) N \ A).card ≤ n) :
    A.card ≤ n / 4 + 1 := by
  exact third_join_upper hn hnpos hN hM (by omega) hr hA ha hh

end Erdos361.Reciprocal
