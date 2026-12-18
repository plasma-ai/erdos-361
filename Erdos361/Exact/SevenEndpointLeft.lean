module

public import Erdos361.Exact.SevenEndpointWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The winning counts just left of 11/24 and just right of 13/24 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The three floors lose less than three terms. A gap covering
these terms and the triangular correction suffices at both cutoffs. -/
private theorem seven_more_wins {n M N : ℕ} (h6 : 6 ∣ n) (hm : n / 3 ≤ M) (hn : N ≤ M)
    (hgap : 24 * M + 42 * triangularInverse (n - 2 * M) + 126 ≤ 11 * n) :
    M - n / 3 + 1 + triangularInverse (n - 2 * M) < sevenMoreCount M n + 2 ∧
      n / 6 + 1 < n / 2 - N + sevenMoreCount N n + 1 := by
  unfold sevenMoreCount
  omega

/-- For each fixed cutoff just below the transition the order-seven
count wins whenever seven does not divide the target. The threshold
may depend on the cutoff. -/
theorem seven_endpoint_left :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 11 / 24 - δ < s → s < 11 / 24 →
      ∀ᶠ n : ℕ in atTop, 30 ∣ n →
        let M := ⌊s * n⌋₊
        let N := n - ⌊(1 - s) * n⌋₊ - 1
        maximumSizeReal s n =
          (if 7 ∣ n then M - n / 3 + 1 + triangularInverse (n - 2 * M)
            else sevenMoreCount M n + 2) ∧
        maximumSizeReal (1 - s) n =
          (if 7 ∣ n then n / 6 + 1 else n / 2 - N + sevenMoreCount N n + 1) := by
  obtain ⟨δ, hδ, hwin⟩ := seven_endpoint_window
  refine ⟨min δ (1 / 8), lt_min hδ (by norm_num), ?_⟩
  intro s hl hu
  have hs : 1 / 3 < s := by linarith [min_le_right δ (1 / 8)]
  have hw : 0 < s - (11 / 24 - δ) := by linarith [min_le_left δ (1 / 8)]
  let a := (11 - 24 * s) / 84
  have ha : 0 < a := by unfold a; linarith
  filter_upwards [hwin, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / (s - (11 / 24 - δ))),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (3 / a),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / a ^ 2)] with n h hn hw' ha' ha''
  intro h30
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : (M : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (by linarith) hnR.le)
  have hm : n / 3 ≤ M := by
    have he : 3 * ((n / 3 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 3 * (n / 3) = n by omega)
    exact Nat.le_floor (by linarith [mul_lt_mul_of_pos_right hs hnR])
  have hf := Nat.floor_le (mul_nonneg (show 0 ≤ 1 - s by linarith) hnR.le)
  have ht : ⌊(1 - s) * n⌋₊ < n := by
    exact_mod_cast (show (⌊(1 - s) * n⌋₊ : ℝ) < n by
      linarith [mul_lt_mul_of_pos_right hs hnR])
  have hN : (11 / 24 - δ) * n ≤ (N : ℝ) ∧ (N : ℝ) ≤ s * n := by
    unfold N
    rw [Nat.cast_sub (by omega : 1 ≤ n - ⌊(1 - s) * n⌋₊), Nat.cast_sub ht.le, Nat.cast_one]
    constructor
    · linarith [(div_lt_iff₀ hw).mp hw']
    · linarith [Nat.lt_floor_add_one ((1 - s) * n)]
  have hNM : N ≤ M := Nat.le_floor hN.2
  have hMN : (N : ℝ) ≤ M := Nat.cast_le.mpr hNM
  have hr : (M : ℝ) ≤ (11 / 24 + δ) * n :=
    hM.trans (mul_le_mul_of_nonneg_right (by linarith) hnR.le)
  have hlow := (h M (hN.1.trans hMN) hr h30).1
  have hhigh := (h N hN.1 (hMN.trans hr) h30).2
  rw [show n - N - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at hhigh
  let L := triangularInverse (n - 2 * M)
  have hL : (L : ℝ) ≤ a * n := by
    have htri : L * (L + 1) / 2 ≤ n - 2 * M := (triangularInverse_spec _).1
    have hsquare : (L : ℝ) ^ 2 ≤ 2 * n := by
      rw [Nat.mul_add, Nat.mul_one] at htri
      exact_mod_cast (show L ^ 2 ≤ 2 * n by rw [sq]; omega)
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hsquare, mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos ha)).mp ha'') hnR]
  have hgap : 24 * M + 42 * L + 126 ≤ 11 * n := by
    have hlarge := (div_lt_iff₀ ha).mp ha'
    unfold a at hL hlarge
    exact_mod_cast (show 24 * (M : ℝ) + 42 * L + 126 ≤ 11 * n by linarith only [hM, hL, hlarge])
  obtain ⟨h₁, h₂⟩ := seven_more_wins (by omega) hm hNM hgap
  change intervalMaximumSize M n = _ ∧ intervalMaximumSize ⌊(1 - s) * n⌋₊ n = _
  simpa only [max_eq_left h₁.le, max_eq_left h₂.le] using And.intro hlow hhigh

end Erdos361.Reciprocal
