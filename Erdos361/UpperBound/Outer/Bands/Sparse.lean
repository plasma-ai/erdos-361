module

public import Erdos361.UpperBound.Outer.Sparse
import Erdos361.UpperBound.Outer.Bands.Quadrature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sparse prefixes with the sharp envelope error -/

@[expose] public section

namespace Erdos361

/-- In a sparse prefix, the exact row count is bounded by the envelope integral and the
sharp trapezoid correction. -/
theorem semigroupPrefixCard_le_of_sparsePhases_sharp {S : AddSubmonoid ℕ} {n x k : ℕ} {s : ℝ}
    (hk : 3 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k)
    (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hsparse : SparsePhases S n x ⌊s * n⌋₊ (2 * k - 2)) :
    let J : ℝ := 2 * k - 2
    let top := J * s / (1 - s)
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤
      n * ((1 - s) / J ^ 2 * (3 * top ^ 2 / 4 + 7 / 12)) +
        top * x / (2 * J) + 7 * (x : ℝ) ^ 2 / (16 * n * (1 - s)) := by
  intro J top
  set E := ⌊s * n⌋₊
  set M := E / x
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hks : (k : ℝ) * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs' (show (0 : ℝ) ≤ k by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hks' : 1 ≤ ((k : ℝ) + 1) * s := by
    have h := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ k + 1 by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hs0 : 0 < s := by nlinarith
  have hu : 0 < 1 - s := by nlinarith
  have hJ : 0 < J := by simp only [J]; linarith
  have hJcast : ((2 * k - 2 : ℕ) : ℝ) = J := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hn (h0 ▸ S.zero_mem)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hER : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hkE : k * E ≤ n := by
    have : (k : ℝ) * E ≤ n := by nlinarith
    exact_mod_cast this
  have hMx : M * x ≤ E := Nat.div_mul_le_self E x
  have hMxR : (M : ℝ) * x ≤ E := by exact_mod_cast hMx
  have htop : 4 / 3 ≤ top := by
    simp only [top, J]
    rw [le_div_iff₀ hu]
    nlinarith
  have htop' : top ≤ 2 := by
    simp only [top, J]
    rw [div_le_iff₀ hu]
    nlinarith
  -- The heights `y i = J (E - i x) / (n (1 - s))` step down by `w = J x / (n (1 - s))`.
  set y₀ := J * E / (n * (1 - s))
  set w := J * x / (n * (1 - s))
  have hw : 0 < w := by positivity
  have hy₀ : y₀ ≤ top := by
    simp only [y₀, top]
    rw [div_le_div_iff₀ (by positivity) hu]
    nlinarith
  have hMw : M * w ≤ y₀ := by
    simp only [w, y₀]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hrow (i : ℕ) (hi : i ∈ Finset.range M) :
      J * (rowResidues S x (E - i * x)).card ≤ x * sparseEnvelope (y₀ - i * w) := by
    have hiM := Finset.mem_range.mp hi
    have hix : i * x + x ≤ E := by
      have := Nat.mul_le_mul_right x (show i + 1 ≤ M by omega)
      rw [Nat.succ_mul] at this
      omega
    obtain ⟨Y, hYdef⟩ : ∃ Y, Y = E - i * x := ⟨_, rfl⟩
    rw [← hYdef]
    have hY : x ≤ Y := by omega
    have hYpos : 0 < Y := by omega
    -- The arity `h = ⌊(n + x - 1) / Y⌋` keeps `h Y < n + x ≤ (h + 1) Y`.
    obtain ⟨h, hhY, hhY'⟩ : ∃ h, h * Y < n + x ∧ n + x ≤ (h + 1) * Y := by
      refine ⟨(n + x - 1) / Y, ?_, ?_⟩
      · have := Nat.div_mul_le_self (n + x - 1) Y
        omega
      · have := Nat.lt_div_mul_add (a := n + x - 1) hYpos
        rw [Nat.add_one_mul]
        omega
    have hhk : k ≤ h := by
      have hlt : k * Y < (h + 1) * Y := by
        have := Nat.mul_le_mul_left k (show Y ≤ E by omega)
        omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
    have hheight : y₀ - i * w = J * Y / (n * (1 - s)) := by
      have hcast : (Y : ℝ) = E - i * x := by
        rw [hYdef, Nat.cast_sub (by omega), Nat.cast_mul]
      rw [hcast]
      simp only [y₀, w]
      field_simp
    have hJy : ((2 * k - 2 : ℕ) : ℝ) ≤ h * (y₀ - i * w) := by
      rw [hJcast, hheight, mul_div_assoc', le_div_iff₀ (by positivity)]
      have hcover : (n : ℝ) + x ≤ (h + 1) * Y := by exact_mod_cast hhY'
      have hYE : (Y : ℝ) ≤ E := by exact_mod_cast (show Y ≤ E by omega)
      nlinarith
    have hbound := row_card_le_sparseEnvelope (by omega) hn hxS hx hdiv hsparse
      (show Y ≤ E by omega) hhk hhY hJy
    rwa [hJcast] at hbound
  have hsum := Finset.sum_le_sum hrow
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hriemann := sum_sparseEnvelope_le_sharp hw.le hMw hy₀ htop htop'
  rw [← Finset.mul_sum] at hriemann
  have hcount := semigroupPrefixCard_eq_sum_rowResidues hxS hx hmin E
  have hcountR : (semigroupPrefixCard S E : ℝ) =
      ∑ i ∈ Finset.range M, ((rowResidues S x (E - i * x)).card : ℝ) := by
    rw [hcount, Nat.cast_sum]
  rw [← hcountR] at hsum
  have hxw : (x : ℝ) = w * (n * (1 - s) / J) := by
    simp only [w]
    field_simp
  have hfactor : 0 < n * (1 - s) / J := by positivity
  have hmain : J * (semigroupPrefixCard S E : ℝ) ≤
      n * (1 - s) / J * (3 * top ^ 2 / 4 + 7 / 12 + w * top / 2 + 7 * w ^ 2 / 16) := by
    calc J * (semigroupPrefixCard S E : ℝ)
        ≤ x * ∑ i ∈ Finset.range M, sparseEnvelope (y₀ - i * w) := hsum
      _ = n * (1 - s) / J * (w * ∑ i ∈ Finset.range M, sparseEnvelope (y₀ - i * w)) := by
          rw [hxw]
          ring
      _ ≤ n * (1 - s) / J * (3 * top ^ 2 / 4 + 7 / 12 + w * top / 2 + 7 * w ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left hriemann hfactor.le
  rw [← le_div_iff₀' hJ] at hmain
  convert hmain using 1
  dsimp only [w]
  field_simp

end Erdos361
