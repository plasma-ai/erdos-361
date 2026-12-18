module

public import Erdos361.Exact.RigidLevNormalize
public import Erdos361.Reciprocal.LevGrowth
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# A finite doubling bound between one sixth and one fifth

The density hypothesis forces all increments after the sixth to fill
the normalized diameter. The first six cannot be saturated at the
sixth step, since that would require the target to be at most five
diameters. This also rules out a nontrivial gcd.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

private theorem fifth_seven_late_growth {B : Finset ℕ} {L : ℕ}
    (hzero : 0 ∈ B) (htop : L ∈ B) (hB : B ⊆ Finset.Icc 0 L)
    (hg : B.gcd id = 1) (hcard : 3 ≤ B.card) (hdense : L ≤ 7 * (B.card - 2))
    (j : ℕ) :
    (repeatedSumset B 6).card + j * L ≤ (repeatedSumset B (6 + j)).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hle := Nat.mul_le_mul_right (B.card - 2) (show 7 ≤ 6 + j + 1 by omega)
    have h := lev_growth hzero htop hB hg hcard (6 + j)
    rw [min_eq_left (by omega : L ≤ (6 + j + 1) * (B.card - 2) + 1)] at h
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (Nat.add_le_add_right ih L).trans h

private theorem fifth_seven_early_growth {B : Finset ℕ} {L : ℕ}
    (hzero : 0 ∈ B) (htop : L ∈ B) (hB : B ⊆ Finset.Icc 0 L)
    (hg : B.gcd id = 1) (hcard : 3 ≤ B.card)
    (hshort : 2 * (repeatedSumset B 6).card ≤ 7 * L) :
    6 * (B.card - 2) < L ∧ 3 * B.card ≤ (B + B).card + 3 ∧
      (B + B).card + 18 * (B.card - 2) ≤ (repeatedSumset B 6).card := by
  have h2 := lev_growth hzero htop hB hg hcard 1
  have h3 := lev_growth hzero htop hB hg hcard 2
  have h4 := lev_growth hzero htop hB hg hcard 3
  have h5 := lev_growth hzero htop hB hg hcard 4
  have h6 := lev_growth hzero htop hB hg hcard 5
  have hone : repeatedSumset B 1 = B := one_nsmul B
  have htwo : repeatedSumset B 2 = B + B := two_nsmul B
  rw [hone, htwo] at h2
  rw [htwo, show 2 + 1 = 3 by rfl] at h3
  rw [show 3 + 1 = 4 by rfl] at h4
  rw [show 4 + 1 = 5 by rfl] at h5
  rw [show 5 + 1 = 6 by rfl] at h6
  have hlt : 6 * (B.card - 2) < L := by
    by_contra! h
    omega
  exact ⟨hlt, by omega, by omega⟩

/-- Near the density of the prime-seven construction, count the first six
increments while retaining the exact cost of doubling. -/
theorem fifth_seven_lev_finite {N n : ℕ} {S : AddSubmonoid ℕ} {A : Finset ℕ}
    (hdiv : 60 ∣ n) (hn : n ∉ S) (hsub : A ⊆ Finset.Icc 1 N)
    (hmem : ∀ x ∈ A, x ∈ S) (hsmall : 5 * N < n)
    (hsize : 2 ≤ A.card) (hdense : N ≤ 7 * (A.card - 1)) (hcover : n ≤ 42 * A.card) :
    A.gcd id = 1 ∧
    3 * A.card ≤ (insert 0 A + insert 0 A).card + 1 ∧
    2 * (insert 0 A + insert 0 A).card + 36 * A.card + n ≤ 12 * A.sup id + 37 ∧
    A.sup id ≤ N := by
  obtain ⟨d, L, B, hdA, hd, hcard, hmax, hN, hzero, htop, hB, hg, hcount, hscale, heq⟩ :=
    rigid_lev_normalize hsub hsize
  have hLE : L ≤ d * L := Nat.le_mul_of_pos_left _ hd
  have hd6 : d ≤ 6 := by
    by_contra! h
    have := Nat.mul_le_mul_right L (show 7 ≤ d by omega)
    omega
  have hdvd : d ∣ n := dvd_trans (by interval_cases d <;> decide : d ∣ 60) hdiv
  have hSB (x : ℕ) (hx : x ∈ B) : d * x ∈ S := by
    by_cases hx0 : x = 0
    · simp [hx0]
    exact hmem _ (hscale x hx hx0)
  have homit := rigid_lev_omission (J := 42) hn hdvd hd hSB hB (by omega)
  have hlate := fifth_seven_late_growth hzero htop hB hg (by omega) (by omega) 36
  rw [show 6 + 36 = 42 by rfl] at hlate
  have hshort : 2 * (repeatedSumset B 6).card ≤ 7 * L := by
    interval_cases d <;> omega
  obtain ⟨hlt, hfirst, hbulk⟩ := fifth_seven_early_growth hzero htop hB hg (by omega) hshort
  have hd1 : d = 1 := by
    by_contra h
    have := Nat.mul_le_mul_right L (show 2 ≤ d by omega)
    omega
  rw [hd1, Nat.mul_one, one_mul] at homit
  rw [hd1, one_mul] at hmax
  rw [← heq hd1]
  omega

end Erdos361.Reciprocal
