module

public import Erdos361.Exact.RigidLevGrowth
public import Erdos361.Exact.RigidLevNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quantitative squeeze from near equality in Lev's growth bound

Write D for n / (k (k+1)). The error depends only on the positive
part of D + 1 - |A| and on k. It bounds the losses in the first two
increments and in the diameter of the original set simultaneously.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

private theorem rigid_lev_losses {n k J d m L b x D E : ℝ}
    (hk : 2 ≤ k) (hJ : k ≤ J) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hL : k * L ≤ n) (hn : n = k * (k + 1) * D)
    (hE : E = 2 * J * (k + 1) * max 0 (D - (m - 1)) + k)
    (hx : x = min (L / (k + 1)) (d * (m - 1)))
    (hfirst : d * m + 2 * x ≤ b)
    (hbulk : 2 * b + ((2 * J - k) * (k + 1) - 6) * x + n ≤ 2 * J * L + k) :
    d * m ≤ D + E ∧ |L - n / k| ≤ E ∧ |b - 3 * D| ≤ 3 * E := by
  let e := max 0 (D - (m - 1))
  have he : 0 ≤ e := le_max_left _ _
  have hk0 : 0 < k := by linarith
  have hr : 0 < k + 1 := by linarith
  have hj : 1 ≤ J := by linarith
  have hsmall : e ≤ E := by
    have : 1 ≤ 2 * J * (k + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right this he
    change E = 2 * J * (k + 1) * e + k at hE
    linarith
  have hpos : 0 ≤ E := he.trans hsmall
  have hLD : L ≤ (k + 1) * D := by
    apply le_of_mul_le_mul_left _ hk0
    linarith
  have hxL : (k + 1) * x ≤ L := by
    rw [mul_comm, ← le_div_iff₀ hr, hx]
    exact min_le_left _ _
  have hxD := le_of_mul_le_mul_left (hxL.trans hLD) hr
  have hxM : x ≤ d * (m - 1) := hx ▸ min_le_right _ _
  have hthree : 3 * x ≤ b := by linarith
  have hdef : L - (k + 1) * x ≤ (k + 1) * e := by
    rw [hx]
    rcases le_total (L / (k + 1)) (d * (m - 1)) with h | h
    · rw [min_eq_left h, mul_div_cancel₀ _ hr.ne']
      linarith [mul_nonneg hr.le he]
    · rw [min_eq_right h]
      have hdiff : D - d * (m - 1) ≤ e := by
        have hmd : m - 1 ≤ d * (m - 1) := by nlinarith
        exact le_trans (by linarith) (le_max_right _ _)
      linarith [mul_le_mul_of_nonneg_left hdiff hr.le]
  have hcost : 2 * (b - 3 * x) + k * (k + 1) * (D - x) ≤ E := by
    have hpaid := mul_le_mul_of_nonneg_left hdef (show 0 ≤ 2 * J by linarith)
    change E = 2 * J * (k + 1) * e + k at hE
    linarith only [hpaid, hn, hE, hbulk]
  have hcharge := mul_nonneg (mul_nonneg hk0.le hr.le) (sub_nonneg.mpr hxD)
  have hxclose : D - x ≤ E := by
    have hfac : 1 ≤ k * (k + 1) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hfac (sub_nonneg.mpr hxD)]
  refine ⟨by linarith, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    apply (div_le_iff₀ hk0).mpr
    linarith [mul_le_mul_of_nonneg_left hxL hk0.le, mul_le_mul_of_nonneg_right hk hpos]
  · have := (le_div_iff₀ hk0).mpr (show L * k ≤ n by linarith)
    linarith

/-- If A has more than n/(k(k+2)) members, its gcd cannot exceed k+1.
Excluding the pure multiples case k+1 makes the gcd a divisor of n.
Then a single error term controls all three inequalities. -/
theorem rigid_lev_finite {k n : ℕ} {S : AddSubmonoid ℕ} {A : Finset ℕ}
    (hk : 2 ≤ k) (hdiv : ∀ j : ℕ, 0 < j → j ≤ k → j ∣ n) (hn : n ∉ S)
    (hsub : A ⊆ Finset.Icc 1 (n / k)) (hmem : ∀ x ∈ A, x ∈ S) (hgcd : A.gcd id ≠ k + 1)
    (hsize : 2 ≤ A.card) (hdense : n < k * (k + 2) * A.card) :
    let D := (n : ℝ) / (k * ((k : ℝ) + 1))
    let E := 4 * (k : ℝ) * (k + 1)^2 * max 0 (D - (A.card - (1 : ℝ))) + k
    ((A.gcd id : ℕ) : ℝ) * A.card ≤ D + E ∧ |((A.sup id : ℕ) : ℝ) - (n : ℝ) / k| ≤ E ∧
      (A.gcd id = 1 → |((insert 0 A + insert 0 A).card : ℝ) - 3 * D| ≤ 3 * E) := by
  intro D E
  obtain ⟨d, L, B, hdA, hd, hcard, hmax, hN, hzero, htop, hB, hg, hcount, hscale, heq⟩ :=
    rigid_lev_normalize hsub hsize
  have hkn := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hN
  have hdk : d ≤ k := by
    by_contra! hlt
    have hle : k + 2 ≤ d := by omega
    apply hdense.not_ge
    rw [Nat.mul_assoc, Nat.mul_comm k]
    exact (Nat.mul_le_mul_right k (Nat.mul_le_mul hle hcard)).trans hkn
  let J := 2 * k * (k + 1)
  have hj : k * (k + 2) ≤ J := by dsimp [J]; nlinarith
  have hJ : k ≤ J := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < k + 2)) hj
  have hcover : n ≤ J * (d * L) :=
    hdense.le.trans (Nat.mul_le_mul hj (hcard.trans (Nat.le_mul_of_pos_left _ hd)))
  have hSB (x : ℕ) (hx : x ∈ B) : d * x ∈ S := by
    by_cases hx0 : x = 0
    · simp [hx0]
    exact hmem _ (hscale x hx hx0)
  have homit := rigid_lev_omission hn (hdiv _ hd hdk) hd hSB hB hcover
  let x := min ((L : ℝ) / (k + 1)) ((A.card : ℝ) - 1)
  have hx : x ≤ (B.card : ℝ) - 2 := by
    rw [hcount, Nat.cast_add, Nat.cast_one]
    linarith [show x ≤ (A.card : ℝ) - 1 from min_le_right _ _]
  have hxL : ((k : ℝ) + 1) * x ≤ L := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < k + 1)]
    exact min_le_left _ _
  obtain ⟨hbulk, hfirst⟩ := rigid_lev_growth hzero htop hB hg (by omega) hk hJ hx hxL
  have hR := Nat.cast_nonneg (α := ℝ) d
  have hdR : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hkr : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hD : (n : ℝ) = k * ((k : ℝ) + 1) * D := by
    dsimp [D]
    rw [mul_div_cancel₀ _ (by positivity)]
  have hE : E = 2 * J * ((k : ℝ) + 1) * max 0 (D - (A.card - (1 : ℝ))) + k := by
    dsimp [E, J]
    push_cast
    ring
  have hprod : (d : ℝ) * x = min (d * (L : ℝ) / (k + 1)) (d * ((A.card : ℝ) - 1)) := by
    rw [mul_div_assoc, ← mul_min_of_nonneg _ _ hR]
  have hone : (d : ℝ) * A.card + 2 * (d * x) ≤ d * ((B + B).card : ℝ) := by
    rw [hcount, Nat.cast_add, Nat.cast_one] at hfirst
    linarith [mul_le_mul_of_nonneg_left hfirst hR]
  have hall : 2 * (d * ((B + B).card : ℝ)) +
      ((2 * (J : ℝ) - k) * (k + 1) - 6) * (d * x) + n ≤ 2 * J * (d * (L : ℝ)) + k := by
    have h := (Nat.cast_le (α := ℝ)).mpr homit
    push_cast at h
    linarith only [h, mul_le_mul_of_nonneg_left hbulk hR,
      show (d : ℝ) ≤ k by exact_mod_cast hdk]
  have hbound : (k : ℝ) * (d * (L : ℝ)) ≤ n := by
    rw [mul_comm]
    exact_mod_cast hkn
  obtain ⟨h1, h2, h3⟩ := rigid_lev_losses hkr (by exact_mod_cast hJ : (k : ℝ) ≤ J) hdR
    (by exact_mod_cast (by omega : 1 ≤ A.card) : (1 : ℝ) ≤ A.card) hbound hD hE hprod hone hall
  rw [← hdA, ← hmax, Nat.cast_mul]
  refine ⟨h1, h2, fun hd1 => ?_⟩
  simpa only [heq hd1, hd1, Nat.cast_one, one_mul] using h3

end Erdos361.Reciprocal
