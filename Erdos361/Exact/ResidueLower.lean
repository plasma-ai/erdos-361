module

public import Erdos361.Reciprocal.Lower
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Erdos361.Reciprocal

/-- The first `m` positive representatives of a nonzero residue `r < q`. -/
private def residueBlock (q r m : ℕ) : Finset ℕ :=
  (Finset.range m).image fun i => q * i + r

private theorem residueBlock_card {q : ℕ} (hq : 0 < q) (r m : ℕ) :
    (residueBlock q r m).card = m := by
  unfold residueBlock
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => q * i + r) by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)), Finset.card_range]

private theorem residueBlock_mod {q r m x : ℕ} (hr : r < q) (hx : x ∈ residueBlock q r m) :
    x % q = r := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem residueBlock_subset {q r m N : ℕ} (hr : 0 < r) (hrq : r < q)
    (hm : m ≤ q) (hN : q * q ≤ N) : residueBlock q r m ⊆ Finset.Icc 1 N := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hiq : i + 1 ≤ q := (Finset.mem_range.mp hi).trans_le hm
  have hle := (Nat.mul_le_mul_left q hiq).trans hN
  rw [Nat.mul_succ] at hle
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- In a subset of the three classes, the sum differs from a multiple of
`q` by the count of positive signs minus the count of negative signs. -/
private theorem signed_residue_sum {q N a b : ℕ}
    (hd : Disjoint (residueBlock q 1 a) (residueBlock q (q - 1) b))
    (hq : 2 ≤ q) (B : Finset ℕ)
    (hB : B ⊆ multiplesInInterval N q ∪ residueBlock q 1 a ∪ residueBlock q (q - 1) b) :
    ∃ s : ℕ, (∑ x ∈ B, x) + (B ∩ residueBlock q (q - 1) b).card =
      q * s + (B ∩ residueBlock q 1 a).card := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x B hx ih =>
    obtain ⟨s, hs⟩ := ih (Finset.Subset.trans (Finset.subset_insert x B) hB)
    have hmem := hB (Finset.mem_insert_self x B)
    rw [Finset.sum_insert hx]
    by_cases hp : x ∈ residueBlock q 1 a
    · have hn := Finset.disjoint_left.mp hd hp
      have hfresh : x ∉ B ∩ residueBlock q 1 a := fun h => hx (Finset.mem_inter.mp h).1
      rw [Finset.insert_inter_of_mem hp, Finset.insert_inter_of_notMem hn,
        Finset.card_insert_of_notMem hfresh]
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
      refine ⟨s + i, ?_⟩
      rw [Nat.mul_add]
      omega
    rw [Finset.insert_inter_of_notMem hp]
    by_cases hn : x ∈ residueBlock q (q - 1) b
    · have hfresh : x ∉ B ∩ residueBlock q (q - 1) b :=
        fun h => hx (Finset.mem_inter.mp h).1
      rw [Finset.insert_inter_of_mem hn, Finset.card_insert_of_notMem hfresh]
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hn
      refine ⟨s + i + 1, ?_⟩
      rw [Nat.mul_succ, Nat.mul_add]
      omega
    rw [Finset.insert_inter_of_notMem hn]
    have hm := (Finset.mem_union.mp ((Finset.mem_union.mp hmem).resolve_right hn)).resolve_right hp
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    refine ⟨s + i, ?_⟩
    rw [Nat.mul_add]
    omega

/-- The Alon–Freiman construction. For `j = n % q`, take every multiple of
`q` and add `j - 1` integers of residue 1 and `q - 1 - j` of residue −1. -/
theorem signed_residue_lower {q N n : ℕ} (hq : 2 ≤ q) (hn : ¬ q ∣ n) (hN : q * q ≤ N) :
    N / q + q - 2 ≤ intervalMaximumSize N n := by
  let j := n % q
  have hqpos : 0 < q := by omega
  have hj : 0 < j := Nat.pos_of_ne_zero (fun h => hn (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hjq : j < q := Nat.mod_lt n hqpos
  let U := residueBlock q 1 (j - 1)
  let V := residueBlock q (q - 1) (q - 1 - j)
  let M := multiplesInInterval N q
  have hu : U.card = j - 1 := residueBlock_card hqpos _ _
  have hv : V.card = q - 1 - j := residueBlock_card hqpos _ _
  have hm (x : ℕ) (hx : x ∈ M) : x % q = 0 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mul_mod_right q i
  have hmu : Disjoint M U := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h1 := residueBlock_mod (show 1 < q by omega) hy
    have h0 := hm x hx
    omega
  have hmv : Disjoint M V := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h1 := residueBlock_mod (show q - 1 < q by omega) hy
    have h0 := hm x hx
    omega
  have huv : Disjoint U V := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h1 := residueBlock_mod (show 1 < q by omega) hx
    have h2 := residueBlock_mod (show q - 1 < q by omega) hy
    have h3 := Finset.card_pos.mpr (show U.Nonempty from ⟨x, hx⟩)
    omega
  have hsub : M ∪ U ∪ V ⊆ Finset.Icc 1 N := by
    refine Finset.union_subset (Finset.union_subset (multiplesInInterval_subset N hqpos) ?_) ?_
    · exact residueBlock_subset (by omega) (by omega) (by omega) hN
    · exact residueBlock_subset (by omega) (by omega) (by omega) hN
  have havoid : Avoids (M ∪ U ∪ V) n := by
    intro B hB hsum
    obtain ⟨s, hs⟩ := signed_residue_sum huv hq B (Finset.mem_powerset.mp hB)
    change (∑ x ∈ B, x) + (B ∩ V).card = q * s + (B ∩ U).card at hs
    rw [hsum] at hs
    have hpos : (B ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
    have hneg : (B ∩ V).card ≤ V.card := Finset.card_le_card Finset.inter_subset_right
    have hnq : j + q * (n / q) = n := Nat.mod_add_div n q
    rcases le_or_gt s (n / q) with h | h
    · have := Nat.mul_le_mul_left q h
      omega
    · have hle : q * (n / q + 1) ≤ q * s := Nat.mul_le_mul_left q h
      rw [Nat.mul_succ] at hle
      omega
  have hcard : (M ∪ U ∪ V).card = N / q + q - 2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hmv, huv⟩),
      Finset.card_union_of_disjoint hmu, hu, hv, show M.card = N / q from
        multiplesInInterval_card N hqpos]
    generalize N / q = t
    omega
  exact hcard ▸ le_intervalMaximumSize hsub havoid

end Erdos361.Reciprocal
