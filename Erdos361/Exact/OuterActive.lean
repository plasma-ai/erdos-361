module

public import Erdos361.Exact.OuterActiveRoom
import Erdos361.Exact.OuterActiveFinite
import Erdos361.Exact.OuterActiveHigh
import Erdos361.Exact.OuterActiveLow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interval counts on the upper part of an open reciprocal band

At the left endpoint the limiting deficit is twice the limiting
width above the reciprocal. Allowing three widths gives a strict
margin, uniform for the two cutoffs and small positive hole densities.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- A single positive allowance for the missing sites ensures
the finite margins even at the left endpoint. -/
private theorem outer_active_margin {k : ℕ} {s : ℝ} {N : ℕ → ℕ} (hk : 6 ≤ k)
    (hl : ((k : ℝ) + 3) / ((k + 1) * (k + 2)) ≤ s) (hu : s < 1 / (k : ℝ))
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, k + 1 ∣ n →
      k * N n ≤ n ∧ ∀ H : ℕ, (H : ℝ) ≤ ε * n →
        OuterActiveRoom k n (N n) (n / (k + 1))
          (triangularInverse (n - k * N n + (k - 1) * k / 2 - 1)) H := by
  let R := ((k : ℝ) + 3) * (k + 1)
  let D := (k : ℝ) + 4
  let Q := R * (16 * ((k : ℝ) + 1) ^ 6)
  have hQ : 0 < Q := by unfold Q R; positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hgap : 0 < R * s - D := by
    apply sub_pos.mpr
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (k : ℝ) + 2 by positivity)
    have h := (div_le_iff₀ (by positivity)).mp hl
    unfold R D
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (k : ℝ) + 3 by positivity)]
  let ε := (R * s - D) / 2 / Q
  have hε : 0 < ε := div_pos (half_pos hgap) hQ
  have hεQ : ε * Q = (R * s - D) / 2 := div_mul_cancel₀ _ hQ.ne'
  have htarget : D + ε * Q < R * s := by linarith
  have hone := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [(hN.const_mul R).eventually (lt_mem_nhds htarget),
    hN.eventually (gt_mem_nhds hu), hone.eventually (gt_mem_nhds (half_pos hε)),
    eventually_gt_atTop 0] with n hlo hhi hsmall hn
  intro hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkN : k * N n ≤ n := by
    rw [lt_div_iff₀ hk', div_mul_eq_mul_div, div_lt_one hn'] at hhi
    exact_mod_cast (show (k : ℝ) * N n ≤ n by linarith)
  refine ⟨hkN, ?_⟩
  intro H hH
  rw [← mul_div_assoc, lt_div_iff₀ hn'] at hlo
  have hsum : (H : ℝ) + 1 ≤ ε * n := by linarith [(div_lt_iff₀ hn').mp hsmall]
  have hbound : (k + 4) * n + ((k + 3) * (k + 1)) * (16 * (k + 1) ^ 6) * (H + 1) ≤
      ((k + 3) * (k + 1)) * N n := by
    have h : D * n + Q * ((H : ℝ) + 1) ≤ R * N n := by
      linarith only [hlo, mul_le_mul_of_nonneg_left hsum hQ.le]
    unfold D Q R at h
    exact_mod_cast h
  have hp := Nat.mul_div_cancel' hd
  apply outer_active_room hk hp.symm hkN
  · have hbase := (Nat.le_add_right _ _).trans hbound
    have h : n + 3 * (n / (k + 1)) ≤ k * N n + 3 * N n := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
      linarith only [hbase, hp]
    omega
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < (k + 3) * (k + 1) by positivity)
    linarith only [hbound, Nat.zero_le n, congrArg ((k + 3) * ·) hp]

/-- The two witnesses are unconditional on the indicated progression.
For either cutoff an avoiding set with a dense prefix interval obeys
the matching upper bound. -/
theorem outer_active {k : ℕ} {s : ℝ} {N : ℕ → ℕ} (hk : 6 ≤ k)
    (hl : ((k : ℝ) + 3) / ((k + 1) * (k + 2)) ≤ s) (hu : s < 1 / (k : ℝ))
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, 2 ∣ n → k + 1 ∣ n →
      outerActiveLow k (N n) n ≤ intervalMaximumSize (N n) n ∧
      n / 2 - n / (k + 1) + 1 ≤ intervalMaximumSize (n - N n - 1) n ∧
      (∀ A ⊆ Icc 1 (N n), Avoids A n →
        ((Ioc (n / (k + 1)) (N n) \ A).card : ℝ) ≤ ε * n → A.card ≤ outerActiveLow k (N n) n) ∧
      (∀ A ⊆ Icc 1 (n - N n - 1), Avoids A n →
        ((Ioc (n / (k + 1)) (N n) \ A).card : ℝ) ≤ ε * n → A.card ≤ n / 2 - n / (k + 1) + 1) := by
  obtain ⟨ε, hε, hm⟩ := outer_active_margin hk hl hu hN
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hm] with n h
  intro heven hd
  obtain ⟨hkN, hroom⟩ := h hd
  obtain ⟨h₁, h₂⟩ := outer_active_lower hk heven hd hkN (hroom 0 (by simp; positivity))
  have hn := (Nat.mul_div_cancel' hd).symm
  refine ⟨h₁, h₂, ?_, ?_⟩
  · intro A hA ha hH
    exact outer_active_left hk hn hkN hA ha (hroom _ hH)
  · intro A hA ha hH
    exact outer_active_right hk hn (Nat.mul_div_cancel' heven).symm hkN hA ha (hroom _ hH)

end Erdos361.Reciprocal
