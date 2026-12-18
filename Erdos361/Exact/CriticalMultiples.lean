module

public import Erdos361.Exact.DenseCompletion
public import Erdos361.Exact.IntervalLower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The multiples case at a critical reciprocal cutoff

When the least nondivisor is k + 1, k exceptional terms might leave
too little room to complete a residue sum. Fixing k − 1 exceptions
then associates each further exception to a distinct missing multiple.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem mem_multiples_of_dvd {q x N : ℕ} (hq : 0 < q)
    (hx : x ∈ Finset.Icc 1 N) (hdiv : q ∣ x) : x ∈ multiplesInInterval N q := by
  obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hx
  exact Finset.mem_image.mpr ⟨x / q, Finset.mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd hx1 hdiv) hq, Nat.div_le_div_right hxN⟩,
    Nat.mul_div_cancel' hdiv⟩

/-- A deficit divisible by q and in range can be completed by distinct
multiples, disjoint from the exceptional terms forming the first sum. -/
theorem forbid_deficit_of_multiples {A B : Finset ℕ} {q k N n : ℕ}
    (hq : 0 < q) (havoid : Avoids A n) (hB : B ⊆ A \ multiplesInInterval N q)
    (hmod : q ∣ n - (∑ b ∈ B, b))
    (hlo : q * (k * (2 * ((multiplesInInterval N q \ A).card + 2 * k) + 3)) ≤
      n - (∑ b ∈ B, b))
    (hhi : n ≤ q * (k * (N / q))) (hle : (∑ b ∈ B, b) ≤ n) : False := by
  obtain ⟨z, hz⟩ := hmod
  have hBA := hB.trans Finset.sdiff_subset
  let C := (Finset.Icc 1 (N / q)).filter (fun i => q * i ∈ A)
  have hC : C ⊆ Finset.Icc 1 (N / q) := Finset.filter_subset _ _
  have hinj : Function.Injective (q * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hq h
  have hscale : C.image (q * ·) = multiplesInInterval N q ∩ A := by
    rw [← Finset.filter_mem_eq_inter, multiplesInInterval, Finset.filter_image]
  have hcount := Finset.card_sdiff_add_card_inter (multiplesInInterval N q) A
  rw [← hscale, Finset.card_image_of_injective _ hinj, multiplesInInterval_card N hq] at hcount
  rw [show (multiplesInInterval N q \ A).card = N / q - C.card by omega, hz] at hlo
  obtain ⟨D, hD, _, hDz⟩ := exists_dense_sum (s := z) (k := k) hC
    (Nat.le_of_mul_le_mul_left hlo hq) (Nat.le_of_mul_le_mul_left (hz.ge.trans
      ((Nat.sub_le n _).trans hhi)) hq)
  have hDA : D.image (q * ·) ⊆ multiplesInInterval N q ∩ A := by
    rw [← hscale]
    exact Finset.image_mono _ hD
  have hd : Disjoint B (D.image (q * ·)) := by
    refine Finset.disjoint_left.mpr fun _ hb hd => ?_
    exact (Finset.mem_sdiff.mp (hB hb)).2 (Finset.mem_inter.mp (hDA hd)).1
  apply havoid (B ∪ D.image (q * ·)) (Finset.mem_powerset.mpr (Finset.union_subset hBA
    (hDA.trans Finset.inter_subset_right)))
  rw [Finset.sum_union hd, Finset.sum_image hinj.injOn, ← Finset.mul_sum, hDz, ← hz,
    Nat.add_sub_of_le hle]

/-- A residue hit using at most k terms must use all k. Its deficit is
a positive multiple up to N and is absent from the original set. -/
private theorem missing_multiple {A B : Finset ℕ} {q k N n : ℕ}
    (hk : 2 ≤ k) (hn : n = k * N) (hq : 0 < q)
    (hA : A ⊆ Finset.Icc 1 N) (havoid : Avoids A n)
    (hsize : 100 * k * k ≤ N / q)
    (hholes : 100 * k * (multiplesInInterval N q \ A).card ≤ N / q)
    (hB : B ⊆ A \ multiplesInInterval N q) (hcard : B.card ≤ k)
    (hmod : (∑ b ∈ B, b) ≡ n [MOD q]) :
    B.card = k ∧ n - (∑ b ∈ B, b) ∈ multiplesInInterval N q \ A := by
  have hBA := hB.trans Finset.sdiff_subset
  have hsum : ∑ b ∈ B, b ≤ B.card * N := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul B (fun b => b) N
      (fun _ hb => (Finset.mem_Icc.mp (hA (hBA hb))).2)
  have hlt : ∑ b ∈ B, b < n :=
    lt_of_le_of_ne (hsum.trans ((Nat.mul_le_mul_right N hcard).trans_eq hn.symm))
      (havoid B (Finset.mem_powerset.mpr hBA))
  have hdiv := (Nat.modEq_iff_dvd' hlt.le).mp hmod
  have hV : 1 ≤ N / q := by nlinarith
  have hsmall : n - (∑ b ∈ B, b) < N := by
    by_contra! hlarge
    have hbudget : 2 * k * (2 * ((multiplesInInterval N q \ A).card + 2 * (2 * k)) + 3) ≤
        N / q := by
      have hkk : k ≤ k * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ k by omega)
      linarith
    have hreach : N ≤ q * (2 * (N / q)) := by
      refine (Nat.lt_mul_div_succ N hq).le.trans (Nat.mul_le_mul_left _ ?_)
      omega
    refine forbid_deficit_of_multiples (k := 2 * k) hq havoid hB hdiv
      ((Nat.mul_le_mul_left q hbudget).trans ((Nat.mul_div_le N q).trans hlarge)) ?_ hlt.le
    calc
      n ≤ k * (q * (2 * (N / q))) := hn.le.trans (Nat.mul_le_mul_left k hreach)
      _ = q * (2 * k * (N / q)) := by ring
  have hmem := mem_multiples_of_dvd hq (Finset.mem_Icc.mpr
    ⟨Nat.sub_pos_of_lt hlt, hsmall.le⟩) hdiv
  refine ⟨?_, Finset.mem_sdiff.mpr ⟨hmem, ?_⟩⟩
  · by_contra! hne
    have hle := Nat.mul_le_mul_right N (show B.card + 1 ≤ k by omega)
    rw [Nat.succ_mul, ← hn] at hle
    omega
  · intro hmemA
    have hnot : n - (∑ b ∈ B, b) ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 hmem
    apply havoid (insert (n - (∑ b ∈ B, b)) B)
      (Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hmemA, hBA⟩))
    rw [Finset.sum_insert hnot, Nat.sub_add_cancel hlt.le]

/-- In the multiples shape the nonmultiples exceeding k − 1 inject into
the missing multiples. This gives the sharp modular bound even when n
is not coprime to k + 1. -/
theorem critical_multiples_count {A : Finset ℕ} {k N n : ℕ}
    (hk : 2 ≤ k) (hn : n = k * N) (hq : k < leastNondivisor n) (hr : ¬ (k + 1) ∣ n)
    (hA : A ⊆ Finset.Icc 1 N) (havoid : Avoids A n)
    (hsize : 100 * k * k ≤ N / (k + 1))
    (hholes : 100 * k * (multiplesInInterval N (k + 1) \ A).card ≤ N / (k + 1)) :
    A.card ≤ N / (k + 1) + k - 1 := by
  let q := k + 1
  let P := multiplesInInterval N q
  let E := A \ P
  have hpos : 0 < q := Nat.succ_pos k
  have heq : q = leastNondivisor n := by
    exact le_antisymm hq (le_of_not_gt fun h => hr (dvd_of_lt_leastNondivisor hpos h))
  have hdiv (x : ℕ) (hx : x ∈ E) : ¬ q ∣ x := by
    obtain ⟨ha, hp⟩ := Finset.mem_sdiff.mp hx
    exact fun h => hp (mem_multiples_of_dvd hpos (hA ha) h)
  have hhit (T : Finset ℕ) (hT : T ⊆ E) (hcard : T.card = k) :
      n - (∑ b ∈ T, b) ∈ P \ A := by
    by_contra hmiss
    have hbound := nonmultiples_card_le heq (fun x hx => hdiv x (hT hx)) (by
      intro B hB _ hmod
      have hle : B.card ≤ k := (Finset.card_le_card hB).trans_eq hcard
      obtain ⟨hsizeB, hhole⟩ := missing_multiple hk hn hpos hA havoid hsize hholes
        (hB.trans hT) hle hmod
      have hsame := Finset.eq_of_subset_of_card_le hB (hcard.le.trans hsizeB.ge)
      rw [hsame] at hhole
      exact hmiss hhole)
    unfold q at hbound
    omega
  have hexcess : E.card ≤ (P \ A).card + (k - 1) := by
    by_cases hmany : k - 1 ≤ E.card
    · obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hmany
      let f := fun x => n - (x + ∑ b ∈ S, b)
      have hmap (x : ℕ) (hx : x ∈ E \ S) : f x ∈ P \ A := by
        obtain ⟨hxE, hxS⟩ := Finset.mem_sdiff.mp hx
        have h := hhit (insert x S) (Finset.insert_subset_iff.mpr ⟨hxE, hS⟩)
          (by rw [Finset.card_insert_of_notMem hxS]; omega)
        rwa [Finset.sum_insert hxS] at h
      have hpositive (x : ℕ) (hx : x ∈ E \ S) : 1 ≤ f x :=
        (Finset.mem_Icc.mp (multiplesInInterval_subset N hpos
          (Finset.mem_sdiff.mp (hmap x hx)).1)).1
      have hcount : (E \ S).card ≤ (P \ A).card := by
        refine Finset.card_le_card_of_injOn f (fun x hx => hmap x hx) ?_
        intro x hx y hy heq
        have hxpos := hpositive x hx
        have hypos := hpositive y hy
        unfold f at *
        omega
      rw [Finset.card_sdiff_of_subset hS] at hcount
      omega
    · omega
  have hcover : E.card + P.card = (P \ A).card + A.card := by
    rw [show E = A \ P from rfl, Finset.card_sdiff_add_card, Finset.card_sdiff_add_card,
      Finset.union_comm]
  rw [show P.card = N / (k + 1) from multiplesInInterval_card N hpos] at hcover
  omega

/-- The modular bound does not exceed the two-interval construction at
the inclusive endpoint. This comparison also works for the strict one
by monotonicity since both endpoints share that construction. -/
theorem critical_multiples_upper {A : Finset ℕ} {k N n : ℕ}
    (hk : 2 ≤ k) (hn : n = k * N) (hq : k < leastNondivisor n) (hr : ¬ (k + 1) ∣ n)
    (hA : A ⊆ Finset.Icc 1 N) (havoid : Avoids A n)
    (hsize : 100 * k * k ≤ N / (k + 1))
    (hholes : 100 * k * (multiplesInInterval N (k + 1) \ A).card ≤ N / (k + 1)) :
    A.card ≤ N - intervalFloor k n + k - 2 := by
  have hbound := critical_multiples_count hk hn hq hr hA havoid hsize hholes
  have hN : k + 1 ≤ N := by
    have hpos : 1 ≤ N / (k + 1) := by nlinarith
    simpa using (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp hpos
  have hT : k + 1 ≤ k * (k + 1) / 2 := by
    have := Nat.mul_le_mul_right (k + 1) hk
    omega
  have hTn : k * (k + 1) / 2 ≤ n :=
    (Nat.div_le_self _ _).trans ((Nat.mul_le_mul_left k hN).trans_eq hn.symm)
  have hfloor : (k + 1) * intervalFloor k n ≤ n - k * (k + 1) / 2 :=
    Nat.mul_div_le _ _
  have hsum : N / (k + 1) + intervalFloor k n + 1 ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k + 1 by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.succ_mul k N]
    have hdiv := Nat.mul_div_le N (k + 1)
    omega
  omega

/-- Density alone forces k + 1 to be a nondivisor. If it divided n,
the empty set would already hit the target residue. -/
theorem critical_multiples_upper_of_dense {A : Finset ℕ} {k N n : ℕ}
    (hk : 2 ≤ k) (hn : n = k * N) (hq : k < leastNondivisor n)
    (hA : A ⊆ Finset.Icc 1 N) (havoid : Avoids A n)
    (hsize : 100 * k * k ≤ N / (k + 1))
    (hholes : 100 * k * (multiplesInInterval N (k + 1) \ A).card ≤ N / (k + 1)) :
    A.card ≤ N - intervalFloor k n + k - 2 := by
  refine critical_multiples_upper hk hn hq ?_ hA havoid hsize hholes
  intro hdiv
  have hmod : (∑ b ∈ (∅ : Finset ℕ), b) ≡ n [MOD k + 1] := by
    rw [Finset.sum_empty, Nat.modEq_iff_dvd' (Nat.zero_le _), Nat.sub_zero]
    exact hdiv
  have hcard := (missing_multiple hk hn (Nat.succ_pos k) hA havoid hsize hholes
    (Finset.empty_subset _) (by simp) hmod).1
  rw [Finset.card_empty] at hcard
  omega

end Erdos361.Reciprocal
