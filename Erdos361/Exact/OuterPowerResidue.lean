module

public import Erdos361.Exact.ResidueUpper
import all Erdos361.Exact.ResidueUpper
import Erdos361.UpperBound.Outer.Counting
import Mathlib.Data.Finset.Max

/-!
# Short representations of a target residue

A shortest representation has no nonempty zero sum. Removing a block
of at most g terms whose sum is divisible by g loses at least one
attainable multiple of g modulo q. There are only q/g such residues,
and the empty sum must remain.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private def blockResidues (q g : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (subsetResidues q A).filter (fun x => g ∣ x)

/-- The full sum of a zero-sum-free set cannot be represented by
any of its proper subsets. -/
private theorem blockResidues_lt {A B : Finset ℕ} {q g : ℕ} (hgq : g ∣ q)
    (hdiv : g ∣ ∑ x ∈ A, x) (hsub : B ⊂ A)
    (hfree : ∀ C ⊆ A, C.Nonempty → ¬ q ∣ ∑ x ∈ C, x) :
    blockResidues q g B ⊂ blockResidues q g A := by
  have hle : blockResidues q g B ⊆ blockResidues q g A :=
    Finset.filter_subset_filter _ (subsetResidues_mono q hsub.1)
  refine (Finset.ssubset_iff_of_subset hle).mpr ⟨(∑ x ∈ A, x) % q,
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨A, Finset.mem_powerset.mpr Finset.Subset.rfl, rfl⟩, (Nat.dvd_mod_iff hgq).mpr hdiv⟩, ?_⟩
  intro h
  obtain ⟨C, hC, hmod⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
  have hCB := Finset.mem_powerset.mp hC
  have hCA := hCB.trans hsub.1
  apply hfree _ (Finset.sdiff_subset (s := A) (t := C))
    (Finset.sdiff_nonempty.mpr fun hback => hsub.2 (hback.trans hCB))
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel' (∑ x ∈ C, x)
  rw [Finset.sum_sdiff hCA, zero_add]
  exact (show (∑ x ∈ C, x) ≡ (∑ x ∈ A, x) [MOD q] from hmod).symm

/-- Count residues while peeling off short blocks. The case g = 1
uses singleton blocks and yields the ordinary zero-sum bound. -/
private theorem blockResidues_bound {q g : ℕ} {A : Finset ℕ} (hq : 0 < q)
    (hgq : g ∣ q) (hdiv : g ∣ ∑ x ∈ A, x)
    (hfree : ∀ C ⊆ A, C.Nonempty → ¬ q ∣ ∑ x ∈ C, x)
    (hblock : ∀ C ⊆ A, C.Nonempty → g ∣ ∑ x ∈ C, x →
      ∃ D ⊆ C, D.Nonempty ∧ D.card ≤ g ∧ g ∣ ∑ x ∈ D, x) :
    A.card ≤ q - g := by
  have hcount : A.card + g ≤ g * (blockResidues q g A).card := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      rcases A.eq_empty_or_nonempty with rfl | hA
      · simp [blockResidues, subsetResidues, Finset.filter_singleton]
      obtain ⟨D, hD, hne, hd, hsum⟩ := hblock A Finset.Subset.rfl hA hdiv
      have hlt := Finset.sdiff_ssubset hD hne
      have hrem : g ∣ ∑ x ∈ A \ D, x := by
        apply (Nat.dvd_add_iff_left hsum).mpr
        rwa [Finset.sum_sdiff hD]
      have hrec := ih _ hlt hrem (fun _ h => hfree _ (h.trans hlt.1))
        (fun _ h => hblock _ (h.trans hlt.1))
      have hmore := Nat.mul_le_mul_left g (Nat.succ_le_of_lt
        (Finset.card_lt_card (blockResidues_lt hgq hdiv hlt hfree)))
      rw [Nat.mul_succ] at hmore
      rw [Finset.card_sdiff_of_subset hD] at hrec
      omega
  have hsub : blockResidues q g A ⊆ (Finset.range (q / g)).image (g * ·) := by
    intro x hx
    obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hx
    have hxq : x < q := by
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hr
      exact Nat.mod_lt _ hq
    refine Finset.mem_image.mpr ⟨x / g, Finset.mem_range.mpr ?_, Nat.mul_div_cancel' hd⟩
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rwa [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hgq]
  have hsize := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hsize
  have hbound := hcount.trans (Nat.mul_le_mul_left g hsize)
  rw [Nat.mul_div_cancel' hgq] at hbound
  omega

private theorem outer_power_block {A : Finset ℕ} {g : ℕ} (hg : 0 < g) (hA : A.Nonempty)
    (hdiv : g ∣ ∑ x ∈ A, x) :
    ∃ D ⊆ A, D.Nonempty ∧ D.card ≤ g ∧ g ∣ ∑ x ∈ D, x := by
  rcases le_or_gt A.card g with h | h
  · exact ⟨A, Finset.Subset.rfl, hA, h, hdiv⟩
  obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq h.le
  by_contra! hno
  have hfree : ∀ B ⊆ C, B.Nonempty → ¬ g ∣ ∑ x ∈ B, x :=
    fun B hB hne => hno B (hB.trans hC) hne ((Finset.card_le_card hB).trans_eq hc)
  have hb := blockResidues_bound hg (one_dvd _) (one_dvd _) hfree (by
    intro B _ hB _
    obtain ⟨x, hx⟩ := hB
    exact ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, by simp, one_dvd _⟩)
  omega

/-- A common divisor of the modulus and the target shortens any
representation of the target residue. -/
theorem outer_power_shorten {n q g : ℕ} {B : Finset ℕ} (hq : 0 < q) (hg : 0 < g)
    (hgq : g ∣ q) (hgn : g ∣ n) (hmod : (∑ b ∈ B, b) ≡ n [MOD q]) :
    ∃ C ⊆ B, C.card ≤ q - g ∧ (∑ b ∈ C, b) ≡ n [MOD q] := by
  let T := B.powerset.filter fun C => (∑ b ∈ C, b) ≡ n [MOD q]
  have hB : B ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hmod⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image T Finset.card ⟨B, hB⟩
  obtain ⟨hCB, hc⟩ := Finset.mem_filter.mp hC
  have hsub := Finset.mem_powerset.mp hCB
  refine ⟨C, hsub, blockResidues_bound hq hgq ((hc.dvd_iff hgq).mpr hgn) ?_
    (fun _ _ => outer_power_block hg), hc⟩
  intro D hD hne hd
  apply (Finset.card_lt_card (Finset.sdiff_ssubset hD hne)).not_ge
  apply hmin
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hsub), ?_⟩
  apply Nat.ModEq.add_right_cancel (Nat.modEq_zero_iff_dvd.mpr hd)
  rwa [Finset.sum_sdiff hD, add_zero]

/-- If inserting a nonmultiple adds no new residue, every multiple of
its residue already occurs, including the target. -/
private theorem powerResidue_grow {A : Finset ℕ} {q n x : ℕ} (hq : 2 ≤ q)
    (hd : ∀ d : ℕ, d ∣ q → d < q → d ∣ n)
    (hx : x ∉ A) (hdiv : ¬ q ∣ x) (hmiss : n % q ∉ subsetResidues q (insert x A)) :
    subsetResidues q A ⊂ subsetResidues q (insert x A) := by
  have hpos : 0 < q := by omega
  have hg : Nat.gcd x q < q := by
    refine lt_of_le_of_ne (Nat.gcd_le_right x hpos) ?_
    intro heq
    exact hdiv (heq ▸ Nat.gcd_dvd_left x q)
  have hgn := hd _ (Nat.gcd_dvd_right x q) hg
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

private theorem powerResidue_card {A : Finset ℕ} {q n : ℕ} (hq : 2 ≤ q)
    (hd : ∀ d : ℕ, d ∣ q → d < q → d ∣ n)
    (hdiv : ∀ x ∈ A, ¬ q ∣ x) (hmiss : n % q ∉ subsetResidues q A) :
    A.card + 1 ≤ (subsetResidues q A).card := by
  induction A using Finset.induction_on with
  | empty => simp [subsetResidues]
  | @insert x A hx ih =>
    have hsub := Finset.subset_insert x A
    have hA := ih (fun y hy => hdiv y (hsub hy)) (fun h => hmiss (subsetResidues_mono q hsub h))
    have hlt := powerResidue_grow hq hd hx (hdiv x (Finset.mem_insert_self x A)) hmiss
    rw [Finset.card_insert_of_notMem hx]
    exact Nat.succ_le_of_lt (hA.trans_lt (Finset.card_lt_card hlt))

/-- Each nonzero residue generates the target when every proper
divisor of q divides n. Only short sums need to be excluded. -/
theorem outer_power_nonmultiples_card_le {A : Finset ℕ} {q n g : ℕ} (hq : 2 ≤ q)
    (_hnd : ¬ q ∣ n) (hd : ∀ d : ℕ, d ∣ q → d < q → d ∣ n)
    (hg : 0 < g) (hgq : g ∣ q) (hgn : g ∣ n)
    (hdiv : ∀ x ∈ A, ¬ q ∣ x)
    (hmiss : ∀ B ⊆ A, B.card ≤ q - g → ¬ (∑ b ∈ B, b) ≡ n [MOD q]) :
    A.card ≤ q - 2 := by
  have hpos : 0 < q := by omega
  by_contra! hcard
  obtain ⟨C, hC, hsize⟩ := Finset.exists_subset_card_eq (show q - 1 ≤ A.card by omega)
  have havoid : n % q ∉ subsetResidues q C := by
    intro h
    obtain ⟨B, hB, hsum⟩ := Finset.mem_image.mp h
    have hBC := Finset.mem_powerset.mp hB
    obtain ⟨D, hD, hsizeD, hmod⟩ := outer_power_shorten (B := B) hpos hg hgq hgn hsum
    exact hmiss D (hD.trans (hBC.trans hC)) hsizeD hmod
  have hsub : subsetResidues q C ⊆ Finset.range q := by
    intro x hx
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hpos)
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
    ⟨n % q, Finset.mem_range.mpr (Nat.mod_lt n hpos), havoid⟩)
  have hle := powerResidue_card hq hd (fun x hx => hdiv x (hC hx)) havoid
  rw [Finset.card_range] at hlt
  omega

end Erdos361.Reciprocal
