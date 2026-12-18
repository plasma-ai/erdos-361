module

public import Erdos361.Reciprocal.Lower
public import Mathlib.Data.Nat.ModEq
import Erdos361.UpperBound.Outer.Counting

/-!
# Counting nonmultiples by subset sums

At the least nondivisor of the target, every nonzero residue generates
a subgroup containing the target residue. Until the target is reached,
each additional nonmultiple therefore contributes a new subset sum.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private def subsetResidues (q : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.powerset.image fun B => (∑ b ∈ B, b) % q

private theorem subsetResidues_mono {A B : Finset ℕ} (q : ℕ) (h : A ⊆ B) :
    subsetResidues q A ⊆ subsetResidues q B :=
  Finset.image_mono _ (Finset.powerset_mono.mpr h)

/-- If inserting a nonmultiple adds no new residue, every multiple of
its residue already occurs, including the target. -/
private theorem subsetResidues_grow {A : Finset ℕ} {q n x : ℕ} (hq : q = leastNondivisor n)
    (hx : x ∉ A) (hdiv : ¬ q ∣ x) (hmiss : n % q ∉ subsetResidues q (insert x A)) :
    subsetResidues q A ⊂ subsetResidues q (insert x A) := by
  have hpos : 0 < q := (show 0 < 2 by decide).trans_le (hq ▸ two_le_leastNondivisor n)
  have hg : Nat.gcd x q < q := by
    refine lt_of_le_of_ne (Nat.gcd_le_right x hpos) ?_
    intro heq
    exact hdiv (heq ▸ Nat.gcd_dvd_left x q)
  have hgn := dvd_of_lt_leastNondivisor (Nat.gcd_pos_of_pos_right x hpos) (hg.trans_eq hq)
  obtain ⟨m, hm⟩ := exists_mul_modEq_of_gcd_dvd hpos hgn
  have hsub := subsetResidues_mono q (Finset.subset_insert x A)
  refine ⟨hsub, fun hback => hmiss (hsub ?_)⟩
  have hall (i : ℕ) : i * x % q ∈ subsetResidues q A := by
    induction i with
    | zero =>
      exact Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
    | succ i ih =>
      obtain ⟨B, hB, hsum⟩ := Finset.mem_image.mp ih
      have hBA := Finset.mem_powerset.mp hB
      apply hback
      refine Finset.mem_image.mpr ⟨insert x B, Finset.mem_powerset.mpr
        (Finset.insert_subset_insert x hBA), ?_⟩
      rw [Finset.sum_insert (fun h => hx (hBA h)), Nat.succ_mul, Nat.add_comm (i * x)]
      exact Nat.ModEq.add_left x hsum
  rw [← show m * x % q = n % q from hm]
  exact hall m

private theorem subsetResidues_card {A : Finset ℕ} {q n : ℕ} (hq : q = leastNondivisor n)
    (hdiv : ∀ x ∈ A, ¬ q ∣ x) (hmiss : n % q ∉ subsetResidues q A) :
    A.card + 1 ≤ (subsetResidues q A).card := by
  induction A using Finset.induction_on with
  | empty => simp [subsetResidues]
  | @insert x A hx ih =>
    have hsub := Finset.subset_insert x A
    have hA := ih (fun y hy => hdiv y (hsub hy)) (fun h => hmiss (subsetResidues_mono q hsub h))
    have hlt := subsetResidues_grow hq hx (hdiv x (Finset.mem_insert_self x A)) hmiss
    rw [Finset.card_insert_of_notMem hx]
    exact Nat.succ_le_of_lt (hA.trans_lt (Finset.card_lt_card hlt))

/-- It suffices to exclude subset sums of at most q − 1 nonmultiples. -/
theorem nonmultiples_card_le {A : Finset ℕ} {q n : ℕ} (hq : q = leastNondivisor n)
    (hdiv : ∀ x ∈ A, ¬ q ∣ x)
    (hmiss : ∀ B ⊆ A, B.card < q → ¬ (∑ b ∈ B, b) ≡ n [MOD q]) :
    A.card ≤ q - 2 := by
  have hq2 : 2 ≤ q := hq ▸ two_le_leastNondivisor n
  have hpos : 0 < q := by omega
  by_contra! hcard
  obtain ⟨C, hC, hsize⟩ := Finset.exists_subset_card_eq (show q - 1 ≤ A.card by omega)
  have havoid : n % q ∉ subsetResidues q C := by
    intro h
    obtain ⟨B, hB, hsum⟩ := Finset.mem_image.mp h
    have hBC := Finset.mem_powerset.mp hB
    exact hmiss B (hBC.trans hC) ((Finset.card_le_card hBC).trans_lt (by omega)) hsum
  have hsub : subsetResidues q C ⊆ Finset.range q := by
    intro x hx
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hpos)
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
    ⟨n % q, Finset.mem_range.mpr (Nat.mod_lt n hpos), havoid⟩)
  have hle := subsetResidues_card hq (fun x hx => hdiv x (hC hx)) havoid
  rw [Finset.card_range] at hlt
  omega

/-- The sharp residue upper bound at the least nondivisor. -/
theorem residue_upper {A : Finset ℕ} {q N n : ℕ} (hq : q = leastNondivisor n)
    (hA : A ⊆ Finset.Icc 1 N)
    (hmiss : ∀ B ⊆ A.filter (fun x => ¬ q ∣ x), B.card < q → ¬ (∑ b ∈ B, b) ≡ n [MOD q]) :
    A.card ≤ N / q + q - 2 := by
  have hq2 : 2 ≤ q := hq ▸ two_le_leastNondivisor n
  have hpos : 0 < q := by omega
  have hsub : A.filter (fun x => q ∣ x) ⊆ multiplesInInterval N q := by
    intro x hx
    obtain ⟨hxA, hdiv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hA hxA)
    refine Finset.mem_image.mpr ⟨x / q, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hxN⟩,
      Nat.mul_div_cancel' hdiv⟩
    exact Nat.div_pos (Nat.le_of_dvd hx1 hdiv) hpos
  have hm := Finset.card_le_card hsub
  rw [multiplesInInterval_card N hpos] at hm
  have he := nonmultiples_card_le hq (fun _ hx => (Finset.mem_filter.mp hx).2) hmiss
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => q ∣ x)
  omega

end Erdos361.Reciprocal
