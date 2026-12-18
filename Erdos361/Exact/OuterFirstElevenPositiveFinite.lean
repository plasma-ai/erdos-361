module

public import Erdos361.Exact.RigidLevNormalize
public import Erdos361.Exact.RigidLevGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lev growth between one tenth and one ninth

The normalized diameter is already attained by the eleventh
increment. Equality in the first ten increments leaves no room
for a nontrivial gcd.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

private theorem eleven_late_growth {B : Finset ℕ} {L : ℕ}
    (hzero : 0 ∈ B) (htop : L ∈ B) (hB : B ⊆ Finset.Icc 0 L)
    (hg : B.gcd id = 1) (hcard : 3 ≤ B.card) (hdense : L ≤ 11 * (B.card - 2))
    (j : ℕ) :
    (repeatedSumset B 10).card + j * L ≤ (repeatedSumset B (10 + j)).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hle := Nat.mul_le_mul_right (B.card - 2) (show 11 ≤ 10 + j + 1 by omega)
    have h := lev_growth hzero htop hB hg hcard (10 + j)
    rw [min_eq_left (by omega : L ≤ (10 + j + 1) * (B.card - 2) + 1)] at h
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (Nat.add_le_add_right ih L).trans h

private theorem eleven_early_growth {B : Finset ℕ} {L : ℕ}
    (hzero : 0 ∈ B) (htop : L ∈ B) (hB : B ⊆ Finset.Icc 0 L)
    (hg : B.gcd id = 1) (hcard : 3 ≤ B.card)
    (hshort : 2 * (repeatedSumset B 10).card ≤ 11 * L) :
    10 * (B.card - 2) < L ∧ 3 * B.card ≤ (B + B).card + 4 ∧
      (B + B).card + 52 * (B.card - 2) ≤ (repeatedSumset B 10).card := by
  have hshort' : 2 * ((repeatedSumset B 10).card : ℝ) ≤ 11 * L := by exact_mod_cast hshort
  have hle : (2 : ℝ) ≤ B.card := by exact_mod_cast (by omega : 2 ≤ B.card)
  have hstep (x : ℝ) (hx : x ≤ (B.card : ℝ) - 2) (hL : 10 * x ≤ L) :
      2 * ((B + B).card : ℝ) + 104 * x ≤ 2 * ((repeatedSumset B 10).card : ℝ) ∧
      (B.card : ℝ) + 2 * x ≤ (B + B).card := by
    convert rigid_lev_growth hzero htop hB hg hcard (by decide : 2 ≤ 9)
      (by decide : 9 ≤ 10) hx (by norm_num; exact hL) using 1; norm_num
  have hlt : 10 * ((B.card : ℝ) - 2) < L := by
    by_contra! h
    obtain ⟨hbulk, hfirst⟩ := hstep (L / 10) (by linarith) (by linarith)
    linarith
  obtain ⟨hbulk, hfirst⟩ := hstep _ le_rfl hlt.le
  refine ⟨?_, ?_, ?_⟩
  · apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ B.card)]
    norm_num
    exact hlt
  · exact_mod_cast (show 3 * (B.card : ℝ) ≤ (B + B).card + 4 by linarith)
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ B.card)]
    norm_num
    linarith

/-- Retain the exact doubling term in the ten unsaturated increments. -/
theorem outer_first_eleven_finite {N n : ℕ} {S : AddSubmonoid ℕ} {A : Finset ℕ}
    (hdiv : ∀ i : ℕ, 0 < i → i ≤ 10 → i ∣ n) (hn : n ∉ S) (hsub : A ⊆ Finset.Icc 1 N)
    (hmem : ∀ x ∈ A, x ∈ S) (hsmall : 9 * N < n)
    (hsize : 2 ≤ A.card) (hdense : N ≤ 11 * (A.card - 1)) (hcover : n ≤ 110 * A.card) :
    A.gcd id = 1 ∧
    3 * A.card ≤ (insert 0 A + insert 0 A).card + 1 ∧
    2 * (insert 0 A + insert 0 A).card + 104 * A.card + n ≤ 20 * A.sup id + 105 ∧
    A.sup id ≤ N := by
  obtain ⟨d, L, B, hdA, hd, hcard, hmax, hN, hzero, htop, hB, hg, hcount, hscale, heq⟩ :=
    rigid_lev_normalize hsub hsize
  have hLE : L ≤ d * L := Nat.le_mul_of_pos_left _ hd
  have hd10 : d ≤ 10 := by
    by_contra! h
    have := Nat.mul_le_mul_right L (show 11 ≤ d by omega)
    omega
  have hSB (x : ℕ) (hx : x ∈ B) : d * x ∈ S := by
    by_cases hx0 : x = 0
    · simp [hx0]
    exact hmem _ (hscale x hx hx0)
  have homit := rigid_lev_omission (J := 110) hn (hdiv d hd hd10) hd hSB hB (by omega)
  have hlate := eleven_late_growth hzero htop hB hg (by omega) (by omega) 100
  rw [show 10 + 100 = 110 by rfl] at hlate
  have hshort : 2 * (repeatedSumset B 10).card ≤ 11 * L := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left d h
    have h₂ := Nat.mul_le_mul_left d hlate
    rw [Nat.mul_succ, Nat.mul_left_comm d 11, Nat.mul_left_comm d 2] at h₁
    rw [Nat.mul_add, Nat.mul_left_comm d 100] at h₂
    rw [Nat.mul_comm _ d, Nat.mul_left_comm d 2] at homit
    omega
  obtain ⟨hlt, hfirst, hbulk⟩ := eleven_early_growth hzero htop hB hg (by omega) hshort
  have hd1 : d = 1 := by
    by_contra h
    have := Nat.mul_le_mul_right L (show 2 ≤ d by omega)
    omega
  rw [hd1, Nat.mul_one, one_mul] at homit
  rw [hd1, one_mul] at hmax
  rw [← heq hd1]
  omega

end Erdos361.Reciprocal
