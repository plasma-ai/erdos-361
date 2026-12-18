module

public import Erdos361.Exact.OuterRowApproxData
public import Erdos361.Exact.SquareRootLower
import Erdos361.Exact.OuterRowApproxActive
import Erdos361.Exact.OuterRowApproxLinear
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Real and moving-cutoff estimates for the outer rows -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {k n N : ℕ} {s : ℝ} {r : OuterRow}

private theorem outer_row_half (hk : 6 ≤ k) (hu : s < 1 / (k : ℝ)) : s < 1 / 2 :=
  hu.trans_le (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ k by omega)))

private theorem outer_row_div (k n : ℕ) :
    ((n / (k + 1) : ℕ) : ℝ) ≤ 1 / ((k : ℝ) + 1) * n := by
  simpa only [Nat.cast_add, Nat.cast_one, one_div, inv_mul_eq_div] using
    (Nat.cast_div_le (α := ℝ) (m := n) (n := k + 1))

/-- Every row has the same leading term in the two columns after
removing the complementary pairs. Only a lower bound is needed
for the growing triangular term. -/
private theorem outer_row_bounds (hk : 6 ≤ k) (hl : n / (k + 1) ≤ N) (hu : N ≤ n / 2)
    (hr : r.Valid k s n) :
    r.slope k s * n ≤ (r.low k N n : ℝ) + 2 * |(N : ℝ) - s * n| + (4 * (k : ℝ) + 20) ∧
    |(r.high k N n : ℝ) - (((n / 2 - N : ℕ) : ℝ) + r.slope k s * n)| ≤
      2 * |(N : ℝ) - s * n| + (4 * (k : ℝ) + 20) := by
  by_cases ha : r = .active
  · subst r
    obtain ⟨h₁, h₂⟩ := outer_row_active_lower (s := s) hk hl hu
    simp only [OuterRow.slope, OuterRow.low, OuterRow.high]
    have h := abs_nonneg ((N : ℝ) - s * n)
    have h' := Nat.cast_nonneg (α := ℝ) k
    exact ⟨by linarith only [h₁, h, h'], by linarith only [h₂, h, h']⟩
  obtain ⟨h₁, h₂⟩ := outer_row_linear hl hr ha
  exact ⟨by linarith only [(abs_le.mp h₁).1], h₂⟩

/-- At the lower real cutoff the active interval contributes its
square root. All other rows have bounded rounding errors. -/
theorem outer_row_low (hk : 6 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s) (hu : s < 1 / (k : ℝ))
    (ht : OuterTarget k n) (hr : r.Valid k s n) :
    |(r.low k ⌊s * n⌋₊ n : ℝ) - r.slope k s * n| ≤ 4 * (k : ℝ) + 30 ∨
    |(r.low k ⌊s * n⌋₊ n : ℝ) - (intervalSlope s * n + intervalRoot s n)| ≤
      4 * (k : ℝ) + 30 := by
  by_cases ha : r = .active
  · subst r
    right
    exact (outer_row_active hk hl hu ht).trans (by linarith)
  have hN : n / (k + 1) ≤ ⌊s * n⌋₊ := Nat.le_floor
    ((outer_row_div k n).trans (mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg n)))
  have hs : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hl.le
  exact Or.inl ((outer_row_linear hN hr ha).1.trans
    (by linarith only [Shared.abs_floor_sub_le hs n]))

/-- The reflected cutoff contributes the shift 1/2 - s to every slope. -/
theorem outer_row_high (hk : 6 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s) (hu : s < 1 / (k : ℝ))
    (ht : OuterTarget k n) (hr : r.Valid k s n) :
    |(r.high k (n - ⌊(1 - s) * n⌋₊ - 1) n : ℝ) - (1 / 2 - s + r.slope k s) * n| ≤
      4 * (k : ℝ) + 30 := by
  let M := ⌊(1 - s) * n⌋₊
  let N := n - M - 1
  have hs := outer_row_half hk hu
  have hs₀ : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hl.le
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hnl : n / (k + 1) ≤ N := by
    by_cases h : n = 0
    · simp [h]
    have h' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hM : (M : ℝ) ≤ (1 - s) * n := Nat.floor_le (mul_nonneg (by linarith) hn)
    have hgap : n / (k + 1) + M < n := by
      exact_mod_cast (show ((n / (k + 1) : ℕ) : ℝ) + M < n by
        linarith only [outer_row_div k n, hM, mul_lt_mul_of_pos_right hl h'])
    unfold N
    omega
  have hnu : N ≤ n / 2 := by
    have hM : (1 - s) * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hgap : n < 2 * (M + 1) := by
      exact_mod_cast (show (n : ℝ) < 2 * ((M : ℝ) + 1) by
        linarith only [hM, mul_le_mul_of_nonneg_right hs.le hn])
    unfold N
    omega
  have hhalf : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    have h : 2 * ((n / 2 : ℕ) : ℝ) = n := by
      exact_mod_cast Nat.mul_div_cancel' (ht 2 (by decide) (by omega))
    linarith
  have hN : |(N : ℝ) - s * n| ≤ 2 := by
    simpa only [N, M, sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
  have h := (outer_row_bounds hk hnl hnu hr).2
  rw [Nat.cast_sub hnu, hhalf] at h
  change |(r.high k N n : ℝ) - (1 / 2 - s + r.slope k s) * n| ≤ _
  exact abs_le.mpr ⟨by linarith only [hN, (abs_le.mp hN).2, (abs_le.mp h).1],
    by linarith only [hN, (abs_le.mp hN).1, (abs_le.mp h).2]⟩

/-- When N/n tends to s the error from moving the cutoff is
sublinear. A competitive prefix therefore reaches every available
row's leading coefficient, whichever column supplies the bound. -/
theorem outer_row_limit {U : Ultrafilter ℕ} {N x : ℕ → ℕ} {m : ℝ}
    (hk : 6 ≤ k) (hl : 1 / ((k : ℝ) + 1) < s) (hu : s < 1 / (k : ℝ))
    (hU : (U : Filter ℕ) ≤ atTop)
    (hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 s))
    (hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 m))
    (hc : ∀ᶠ n : ℕ in U, OuterTarget k n ∧ OuterCompetitive k s (N n) n (x n))
    (hr : ∀ᶠ n : ℕ in U, r.Valid k s n) : r.slope k s ≤ m := by
  let C := 4 * (k : ℝ) + 20
  have hy : Tendsto (fun n => (x n : ℝ) / n + 2 * |(N n : ℝ) / n - s| + C / n) U (𝓝 m) := by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using
      (hx.add ((hN.sub_const s).abs.const_mul 2)).add
        ((tendsto_const_div_atTop_nhds_zero_nat C).mono_left hU)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hy
  filter_upwards [hc, hr, hU (eventually_gt_atTop 0), hN.eventually (lt_mem_nhds hl),
    hN.eventually (gt_mem_nhds (outer_row_half hk hu))] with n hc hr hn h₁ h₂
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnl : n / (k + 1) ≤ N n := by
    exact_mod_cast ((outer_row_div k n).trans ((lt_div_iff₀ hn').mp h₁).le)
  have hnu : N n ≤ n / 2 := by
    have h : 2 * N n ≤ n := by
      exact_mod_cast (show 2 * (N n : ℝ) ≤ n by linarith only [(div_lt_iff₀ hn').mp h₂])
    omega
  have herr : |(N n : ℝ) / n - s| * n = |(N n : ℝ) - s * n| := by
    calc
      _ = |(N n : ℝ) / n - s| * |(n : ℝ)| := by rw [abs_of_pos hn']
      _ = _ := by rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hn'.ne']
  apply le_of_mul_le_mul_right _ hn'
  rw [add_mul, add_mul, div_mul_cancel₀ _ hn'.ne', mul_assoc, herr,
    div_mul_cancel₀ _ hn'.ne']
  obtain ⟨hlo, hhi⟩ := outer_row_bounds hk hnl hnu hr
  rcases hc.2 r hr with h | h
  · unfold C
    linarith only [hlo, (Nat.cast_le (α := ℝ)).mpr h]
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_add] at h'
  unfold C
  linarith only [h', (abs_le.mp hhi).1]

end Erdos361.Reciprocal
