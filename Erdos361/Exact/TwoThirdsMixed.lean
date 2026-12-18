module

public import Erdos361.Exact.MixedResidues
import Erdos361.Exact.MixedNear
import Erdos361.Exact.RampFiveUpperHigh
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# The two modulo-five progressions at two thirds

Use the reciprocal mixed case on the prefix through n / 3. Three
nearby label-one terms force a lower bound on every nonmultiple,
including those in the shorter reflected prefix.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem two_thirds_edge {n : ℕ} {A : Finset ℕ}
    (h6 : 6 ∣ n) (h5 : ¬ 5 ∣ n) (ha : Avoids A n)
    (hholes : 100000 * ((multiplesInInterval (n / 3) 5 \ A).card + 1) ≤ n)
    (hnear : 100000 * ((((Finset.Ioc (n / 4) (n / 3)).filter
      (fun x => 5 ∣ x + n)) \ A).card + 1) ≤ n) :
    ∀ x ∈ A ∩ Finset.Icc 1 (n / 3 - 1), 5 ∣ x ∨ (5 ∣ x + n ∧ n ≤ 4 * x + (n / 3 - 1) + 1) := by
  let P := A ∩ Finset.Icc 1 (n / 3)
  have hP : Avoids P n := fun B hb =>
    ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hb).trans Finset.inter_subset_left))
  have hm : multiplesInInterval (n / 3) 5 \ P ⊆ multiplesInInterval (n / 3) 5 \ A := by
    intro y hy
    obtain ⟨hym, hyn⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨hym, fun hyA => hyn (Finset.mem_inter.mpr
      ⟨hyA, multiplesInInterval_subset _ (by decide) hym⟩)⟩
  have hh := Finset.card_le_card hm
  let C := P.filter (fun z => 5 ∣ z + n ∧ 128 * z ≤ 32 * n + n / 3)
  have hterms : 4 ≤ C.card := by
    have hq : ((Finset.Ioc (n / 4) (n / 3)).filter (fun x => 5 ∣ x + n)) \ P ⊆
        ((Finset.Ioc (n / 4) (n / 3)).filter (fun x => 5 ∣ x + n)) \ A := by
      intro y hy
      obtain ⟨hyq, hyn⟩ := Finset.mem_sdiff.mp hy
      have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hyq).1
      exact Finset.mem_sdiff.mpr ⟨hyq, fun hyA => hyn (Finset.mem_inter.mpr
        ⟨hyA, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)⟩
    have := Finset.card_le_card hq
    exact mixed_near (A := P) (k := 3) (N := n / 3) (n := n) (by decide) (by omega) rfl
      (by norm_num; omega)
  have hcop : Nat.Coprime n 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
  have hclass := (mixed_residues (k := 3) (N := n / 3) (by decide) (by omega) hcop
    (show P ⊆ Finset.Icc 1 (n / 3) from Finset.inter_subset_right) hP
    (by omega) (by norm_num; omega) hterms).1
  intro x hx
  obtain ⟨hxA, hxN⟩ := Finset.mem_inter.mp hx
  have := Finset.mem_Icc.mp hxN
  have hxP : x ∈ P := Finset.mem_inter.mpr ⟨hxA, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  by_cases hx5 : 5 ∣ x
  · exact Or.inl hx5
  have hxmod : 5 ∣ x + n := hclass x hxP hx5
  refine Or.inr ⟨hxmod, ?_⟩
  by_contra! hlow
  have hpred := Finset.pred_card_le_card_erase (s := C) (a := x)
  obtain ⟨D, hD, hd⟩ := Finset.exists_subset_card_eq (show 3 ≤ (C.erase x).card by omega)
  have hDC := hD.trans (Finset.erase_subset _ _)
  have hnot : x ∉ D := fun h => (Finset.mem_erase.mp (hD h)).1 rfl
  have hmod (b : ℕ) (hb : b ∈ insert x D) : 5 ∣ b + n := by
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact hxmod
    · exact (Finset.mem_filter.mp (hDC h)).2.1
  have hB : insert x D ⊆ P \ multiplesInInterval (n / 3) 5 := by
    intro b hb
    refine Finset.mem_sdiff.mpr ⟨Finset.insert_subset hxP
      (hDC.trans (Finset.filter_subset _ _)) hb, ?_⟩
    have hbmod := hmod b hb
    intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    omega
  have hsum := Finset.sum_le_sum (fun _ hb => (Finset.mem_filter.mp (hDC hb)).2.2)
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hd] at hsum
  have hdiv : 5 ∣ ∑ b ∈ insert x D, (b + n) := Finset.dvd_sum hmod
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.card_insert_of_notMem hnot, hd, Finset.sum_insert hnot] at hdiv
  apply forbid_deficit_of_multiples (k := 6) (by decide) hP hB <;>
    try rw [Finset.sum_insert hnot]
  all_goals omega

/-- With both progressions dense, the complementary pair bound gives the
same upper bound whether or not the target is divisible by four. -/
theorem two_thirds_mixed {n : ℕ} {A : Finset ℕ}
    (h6 : 6 ∣ n) (h5 : ¬ 5 ∣ n) (hA : A ⊆ Finset.Icc 1 (2 * n / 3)) (ha : Avoids A n)
    (hholes : 100000 * ((multiplesInInterval (n / 3) 5 \ A).card + 1) ≤ n)
    (hnear : 100000 * ((((Finset.Ioc (n / 4) (n / 3)).filter
      (fun x => 5 ∣ x + n)) \ A).card + 1) ≤ n) :
    A.card ≤ n / 4 + 1 := by
  have hM : n - (n / 3 - 1) - 1 = 2 * n / 3 := by omega
  exact ramp_five_upper_endpoint (N := n / 3 - 1) h6 h5 rfl (by omega)
    (by rwa [hM]) ha (two_thirds_edge h6 h5 ha hholes hnear)

end Erdos361.Reciprocal
