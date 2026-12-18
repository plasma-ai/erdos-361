module

public import Erdos361.Exact.TwoThirdsShapes
import Erdos361.Exact.TwoThirdsMultiples
import Erdos361.Exact.TwoThirdsMixed
import Erdos361.Exact.ThirdUpper
import Erdos361.Exact.ThirdWitness
import Erdos361.Exact.OuterPairs
import Erdos361.Reciprocal.Upper

/-!
# Exact count at two thirds on multiples of six

A counterexample has a competitive prefix even when the site n / 3
is left out. Classify that prefix at the inclusive cutoff, then use the
corresponding upper bound on the entire set.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- In all three cases it suffices to know the shape of the smaller
prefix, since the holes can only decrease when restoring the other sites. -/
private theorem two_thirds_upper {n : ℕ} {A : Finset ℕ} (h6 : 6 ∣ n)
    (hn : 1000000 ≤ n) (hA : A ⊆ Finset.Icc 1 (2 * n / 3)) (ha : Avoids A n)
    (hshape : ThirdPrefix 100000 n (A ∩ Finset.Icc 1 (n / 3 - 1))) :
    A.card ≤ n / 4 + 1 := by
  have hsub {D : Finset ℕ} (hh : 100000 * ((D \ (A ∩ Finset.Icc 1 (n / 3 - 1))).card + 1) ≤ n) :
      100000 * ((D \ A).card + 1) ≤ n := by
    have hle : D \ A ⊆ D \ (A ∩ Finset.Icc 1 (n / 3 - 1)) :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.inter_subset_left
    exact (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Finset.card_le_card hle))).trans hh
  cases hshape with
  | interval hh =>
    apply third_upper (N := n / 3 - 1) h6 hn (by omega) (by omega) (by omega) (by omega) hA ha
    have hle : Finset.Ioc (n / 4) (n / 3 - 1) \ A ⊆ Finset.Ioc (n / 4) (n / 3) \ A :=
      Finset.sdiff_subset_sdiff (Finset.Ioc_subset_Ioc_right (Nat.sub_le _ _)) (Finset.Subset.refl _)
    have := Finset.card_le_card hle
    have := hsub hh
    omega
  | multiples hh =>
    apply two_thirds_multiples h6 hA ha
    have := hsub hh
    omega
  | mixed h5 h hnear => exact two_thirds_mixed h6 h5 hA ha (hsub h) (hsub hnear)

/-- At two thirds the three competing shapes all give the same value. -/
theorem two_thirds_exact :
    ∀ᶠ n in atTop, 6 ∣ n → maximumSizeReal (2 / 3) n = n / 4 + 1 := by
  filter_upwards [two_thirds_shapes 100000, eventually_ge_atTop 1000000] with n hs hn
  intro h6
  have hfloor : ⌊(2 / 3 : ℝ) * n⌋₊ = 2 * n / 3 := by
    rw [div_mul_eq_mul_div]
    exact_mod_cast (Nat.floor_div_eq_div (K := ℝ) (2 * n) 3)
  change intervalMaximumSize ⌊(2 / 3 : ℝ) * n⌋₊ n = _
  rw [hfloor]
  let N := n / 3 - 1
  have hNM : N = n - 2 * n / 3 - 1 := by unfold N; omega
  refine le_antisymm ?_ (third_witness h6 hNM (by omega) (by omega) (by omega))
  apply intervalMaximumSize_le
  intro A hA ha
  by_contra! hlarge
  have hp := outer_pairs (N := N) (by omega)
    (show A ⊆ Finset.Icc 1 (n - N - 1) by
      rw [show n - N - 1 = 2 * n / 3 by omega]
      exact hA) ha
  let C := A ∩ Finset.Icc 1 N
  have hsize : n / 3 - n / 4 ≤ C.card := by
    unfold C
    unfold N at *
    omega
  have hsub : C ⊆ Finset.Icc 1 (n / 3) :=
    Finset.inter_subset_right.trans (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
  have hav : Avoids C n := fun B hB =>
    ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
  exact hlarge.not_ge (two_thirds_upper h6 hn hA ha (hs h6 C hsub hav hsize))

end Erdos361.Reciprocal
