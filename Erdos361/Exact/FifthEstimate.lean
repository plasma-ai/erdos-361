module

public import Erdos361.Exact.FifthReal
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.SquareRootCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The square-root estimate between one sixth and one fifth

The four linear rows have the same underlying counts in the two
columns. At the reflected cutoff the shift is half the target
less the reflected prefix. Only the first row of the lower column
contains a triangular correction.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Strip off the common shift and the bounded constants. A row
set to zero by a divisibility test cannot attain the maximum. -/
private theorem fifth_row_choice {n N A B X i j k l C : ℕ} (hA : 0 < A)
    (hc : max (max i j) (max k l) ≤ C)
    (he : X = max (max A (B + n / 42 + i))
      (max (if 8 ∣ n then 0 else B + N / 8 + j)
        (max (if 11 ∣ n then 0 else B + fifthEleven N n + k)
          (if 13 ∣ n then 0 else B + fifthThirteen N n + l)))) :
    X = A ∨ ∃ Y ∈ ({n / 42, N / 8, fifthEleven N n, fifthThirteen N n} : Finset ℕ),
      B + Y ≤ X ∧ X ≤ B + Y + C := by
  simp only [max_le_iff] at hc
  have hpos : 0 < X := hA.trans_le (he.symm ▸ le_max_of_le_left (le_max_left _ _))
  have pick (a b c d e : ℕ) (h : X = max (max a b) (max c (max d e))) :
      X = a ∨ X = b ∨ X = c ∨ X = d ∨ X = e := by omega
  rcases pick _ _ _ _ _ he with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨n / 42, by simp, by omega, by omega⟩
  · split at h
    · omega
    · exact Or.inr ⟨N / 8, by simp, by omega, by omega⟩
  · split at h
    · omega
    · exact Or.inr ⟨fifthEleven N n, by simp, by omega, by omega⟩
  · split at h
    · omega
    · exact Or.inr ⟨fifthThirteen N n, by simp, by omega, by omega⟩

/-- The four possible linear coefficients before the reflected shift. -/
private noncomputable def fifthSlopes (s : ℝ) : Finset ℝ :=
  {1 / 42, s / 8, (20 * s - 1) / 110, (12 * s - 1) / 52}

private theorem fifth_row_approx {n N Y : ℕ} {s : ℝ} (hd : 420 ∣ n) (hl : n / 6 ≤ N)
    (hN : |(N : ℝ) - s * n| ≤ 2)
    (hY : Y ∈ ({n / 42, N / 8, fifthEleven N n, fifthThirteen N n} : Finset ℕ)) :
    ∃ a ∈ fifthSlopes s, |(Y : ℝ) - a * n| ≤ 4 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hY
  rcases hY with rfl | rfl | rfl | rfl
  · refine ⟨1 / 42, by simp [fifthSlopes], ?_⟩
    have h : 42 * ((n / 42 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 42 * (n / 42) = n by omega)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine ⟨s / 8, by simp [fifthSlopes], ?_⟩
    have h : 8 * ((N / 8 : ℕ) : ℝ) ≤ N ∧ (N : ℝ) ≤ 8 * ((N / 8 : ℕ) : ℝ) + 7 := by
      exact_mod_cast (show 8 * (N / 8) ≤ N ∧ N ≤ 8 * (N / 8) + 7 by omega)
    exact abs_le.mpr ⟨by linarith only [h.2, h₁], by linarith only [h.1, h₂]⟩
  · refine ⟨(20 * s - 1) / 110, by simp [fifthSlopes], ?_⟩
    have h : 110 * (fifthEleven N n : ℝ) + n ≤ 20 * N ∧
        20 * (N : ℝ) ≤ 110 * fifthEleven N n + n + 220 := by
      exact_mod_cast (show 110 * fifthEleven N n + n ≤ 20 * N ∧
        20 * N ≤ 110 * fifthEleven N n + n + 220 by unfold fifthEleven; omega)
    exact abs_le.mpr ⟨by linarith only [h.2, h₁], by linarith only [h.1, h₂]⟩
  · refine ⟨(12 * s - 1) / 52, by simp [fifthSlopes], ?_⟩
    have h : 52 * (fifthThirteen N n : ℝ) + n ≤ 12 * N ∧
        12 * (N : ℝ) ≤ 52 * fifthThirteen N n + n + 156 := by
      exact_mod_cast (show 52 * fifthThirteen N n + n ≤ 12 * N ∧
        12 * N ≤ 52 * fifthThirteen N n + n + 156 by unfold fifthThirteen; omega)
    exact abs_le.mpr ⟨by linarith only [h.2, h₁], by linarith only [h.1, h₂]⟩

/-- Rounding and the nine extra units change the triangular budget by at most fourteen. -/
private theorem fifth_interval_approx {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5)
    {n : ℕ} (hd : 420 ∣ n) :
    |((⌊s * n⌋₊ - n / 6 + 3 + triangularInverse (n - 5 * ⌊s * n⌋₊ + 9) : ℕ) : ℝ) -
      (intervalSlope s * n + intervalRoot s n)| ≤ 11 := by
  have hs : 0 < s := by linarith
  have hk : ⌊1 / s⌋₊ = 5 := by
    rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hs, div_lt_iff₀ hs]
    norm_num
    constructor <;> linarith
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h6 : ((n / 6 : ℕ) : ℝ) = 1 / 6 * n := by
    linarith [show 6 * ((n / 6 : ℕ) : ℝ) = n by exact_mod_cast (show 6 * (n / 6) = n by omega)]
  have hM : n / 6 ≤ ⌊s * n⌋₊ :=
    Nat.le_floor (h6.le.trans (mul_le_mul_of_nonneg_right hl.le hn))
  have hlo := Nat.floor_le (mul_nonneg hs.le hn)
  have hhi := Nat.lt_floor_add_one (s * n)
  have h5 : 5 * ⌊s * n⌋₊ ≤ n := by
    exact_mod_cast (show 5 * (⌊s * n⌋₊ : ℝ) ≤ n by
      linarith [mul_le_mul_of_nonneg_right hu.le hn])
  have hx : 0 ≤ (1 - 5 * s) * n := mul_nonneg (by linarith) hn
  have hgap : |((n - 5 * ⌊s * n⌋₊ + 9 : ℕ) : ℝ) - (1 - 5 * s) * n| ≤ 14 := by
    rw [Nat.cast_add, Nat.cast_sub h5, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨h₁, h₂⟩ := abs_le.mp (triangularInverse_approx hx hgap)
  have hr : Real.sqrt (2 * 14) ≤ 6 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hM, Nat.cast_ofNat, h6,
    intervalSlope, intervalRoot, hk, Nat.cast_ofNat, show (5 : ℝ) + 1 = 6 by norm_num]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Both exact formulas give the two-term estimate, even at ties
between an interval and any of the four linear rows. -/
theorem square_root_fifth_of_exact {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5)
    (he : ∀ᶠ n : ℕ in atTop, 420 ∣ n →
      maximumSizeReal s n = fifthLow ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = fifthHigh (n - ⌊(1 - s) * n⌋₊ - 1) n) :
    SquareRootBound s (fun n => 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 420 ∣ n) := by
  constructor
  · apply square_root_of_rows (by linarith) (fifthSlopes s) 11
    filter_upwards [he, fifth_real_room hl hu] with n h hroom
    intro hd
    let N := ⌊s * n⌋₊
    have hN : |(N : ℝ) - s * n| ≤ 2 := Shared.abs_floor_sub_le (by linarith) n
    have hl' := (hroom.2.2 N (Or.inl rfl)).1
    rw [(h hd).1]
    rcases fifth_row_choice (N := N) (n := n) (B := 0) (X := fifthLow N n)
        (A := N - n / 6 + 3 + triangularInverse (n - 5 * N + 9))
        (i := 7) (j := 6) (k := 5) (l := 4) (C := 7) (by omega)
        (by decide) (by simp [fifthLow]) with
      hrow | ⟨Y, hY, hlo, hhi⟩
    · right
      rw [hrow]
      exact ⟨by linarith, fifth_interval_approx hl hu hd⟩
    obtain ⟨a, ha, hb⟩ := fifth_row_approx hd (by omega) hN hY
    have h₁ : (Y : ℝ) ≤ fifthLow N n := by exact_mod_cast (show Y ≤ fifthLow N n by omega)
    have h₂ : (fifthLow N n : ℝ) ≤ Y + 7 := by
      exact_mod_cast (show fifthLow N n ≤ Y + 7 by omega)
    exact Or.inl ⟨a, ha, abs_le.mpr ⟨by linarith only [h₁, (abs_le.mp hb).1],
      by linarith only [h₂, (abs_le.mp hb).2]⟩⟩
  · apply square_root_of_linear (by linarith)
    refine ⟨insert (1 / 3) ((fifthSlopes s).image fun a => 1 / 2 - s + a), 7, ?_⟩
    filter_upwards [he, fifth_real_room hl hu] with n h hroom
    intro hd
    let N := n - ⌊(1 - s) * n⌋₊ - 1
    have hN : |(N : ℝ) - s * n| ≤ 2 := by
      simpa only [N, sub_sub_cancel] using
        Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
    obtain ⟨hl', hu'⟩ := hroom.2.2 N (Or.inr rfl)
    rw [(h hd).2]
    rcases fifth_row_choice (N := N) (n := n) (B := n / 2 - N) (X := fifthHigh N n)
        (A := n / 2 - n / 6 + 1) (i := 1) (j := 0) (k := 1) (l := 1) (C := 1)
        (by omega) (by decide) (by simp [fifthHigh]) with
      hrow | ⟨Y, hY, hlo, hhi⟩
    · refine ⟨1 / 3, Finset.mem_insert_self _ _, ?_⟩
      have h₁ : 3 * (fifthHigh N n : ℝ) = n + 3 := by
        exact_mod_cast (show 3 * fifthHigh N n = n + 3 by omega)
      exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₁]⟩
    obtain ⟨a, ha, hb⟩ := fifth_row_approx hd (by omega) hN hY
    refine ⟨1 / 2 - s + a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha), ?_⟩
    have h₁ : (n : ℝ) + 2 * Y ≤ 2 * fifthHigh N n + 2 * N := by
      exact_mod_cast (show n + 2 * Y ≤ 2 * fifthHigh N n + 2 * N by omega)
    have h₂ : 2 * (fifthHigh N n : ℝ) + 2 * N ≤ n + 2 * Y + 2 := by
      exact_mod_cast (show 2 * fifthHigh N n + 2 * N ≤ n + 2 * Y + 2 by omega)
    exact abs_le.mpr ⟨by linarith only [h₁, (abs_le.mp hb).1, (abs_le.mp hN).2],
      by linarith only [h₂, (abs_le.mp hb).2, (abs_le.mp hN).1]⟩

/-- The exceptional modulus for both cutoffs is sixty. -/
theorem square_root_fifth_outer {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5) :
    SquareRootBound s (fun n => ¬ 60 ∣ n) ∧ SquareRootBound (1 - s) (fun n => ¬ 60 ∣ n) := by
  have hs : 0 < s := by linarith
  have hceil : ⌈1 / s⌉₊ = 6 := by
    rw [Nat.ceil_eq_iff (by decide), lt_div_iff₀ hs, div_le_iff₀ hs]
    norm_num
    constructor <;> linarith
  have hmin : s ≤ 1 - s := by linarith
  have hmod : outerModulus s = 60 := by
    rw [outerModulus, min_eq_left hmin, hceil]
    decide
  have hmod' : outerModulus (1 - s) = 60 := by
    rw [outerModulus, sub_sub_cancel, min_eq_right hmin, hceil]
    decide
  have hlo := square_root_outer hs (by linarith)
  have hhi := square_root_outer (show 0 < 1 - s by linarith) (by linarith)
  rw [hmod] at hlo
  rw [hmod'] at hhi
  exact ⟨hlo, hhi⟩

end Erdos361.Reciprocal
