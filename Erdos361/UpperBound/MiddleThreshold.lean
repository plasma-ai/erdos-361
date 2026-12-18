module

public import Erdos361.RealParameters
import Mathlib.Tactic.Linarith

/-! # Cutoff transfers and finite arithmetic tables for upper bounds -/

@[expose] public section

namespace Erdos361

/-- An asymptotic upper bound for the normalized maximum on multiples of a fixed integer. -/
def MiddleThreshold (d : ℕ) (s v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, d ∣ n → (maximumSizeReal s n : ℝ) / n ≤ v + ε

/-- A bound on multiples of a divisor holds on multiples of any of its multiples. -/
theorem MiddleThreshold.restrict {d g : ℕ} {s v : ℝ} (h : MiddleThreshold d s v)
    (hdg : d ∣ g) : MiddleThreshold g s v := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn hg => hN n hn (hdg.trans hg)⟩

/-- Raising the cutoff costs at most its increase times the target plus one rounding unit. -/
theorem maximumSizeReal_le_add_cutoff_increase (s t : ℝ) (n : ℕ) :
    (maximumSizeReal s n : ℝ) ≤ maximumSizeReal t n + max 0 (s - t) * n + 1 := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hchange := maximumSizeReal_le_of_endpoint_change t s n
  by_cases he : ⌊s * n⌋₊ ≤ ⌊t * n⌋₊
  · rw [Nat.sub_eq_zero_of_le he, Nat.add_zero] at hchange
    have hreal : (maximumSizeReal s n : ℝ) ≤ maximumSizeReal t n := by exact_mod_cast hchange
    linarith [mul_nonneg (le_max_left 0 (s - t)) hn]
  have hpos : 0 < ⌊s * n⌋₊ := by omega
  have hs : 0 ≤ s * n := by
    by_contra! hneg
    have hz := Nat.floor_eq_zero.mpr (hneg.trans zero_lt_one)
    omega
  have hreal : (maximumSizeReal s n : ℝ) ≤ maximumSizeReal t n +
      ((⌊s * n⌋₊ - ⌊t * n⌋₊ : ℕ) : ℝ) := by exact_mod_cast hchange
  rw [Nat.cast_sub (le_of_not_ge he)] at hreal
  have hmul := mul_le_mul_of_nonneg_right (le_max_right 0 (s - t)) hn
  rw [sub_mul] at hmul
  linarith [Nat.floor_le hs, Nat.lt_floor_add_one (t * n)]

/-- A threshold transfers across any change of cutoff covered by the proposed increase in value. -/
theorem MiddleThreshold.transfer {d : ℕ} {s t v w : ℝ} (h : MiddleThreshold d t v)
    (hvw : v + max 0 (s - t) ≤ w) : MiddleThreshold d s w := by
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N (K+1), ?_⟩
  intro n hn hd
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcost := (div_lt_iff₀ hε).mp (hK.trans_le hKn)
  have h1 : 1 / (n : ℝ) ≤ ε / 2 := (div_le_iff₀ hpos).mpr (by linarith)
  have hinc := div_le_div_of_nonneg_right (maximumSizeReal_le_add_cutoff_increase s t n) hpos.le
  rw [add_div, add_div, mul_div_cancel_right₀ _ hpos.ne'] at hinc
  linarith [hN n ((le_max_left ..).trans hn) hd]

/-- A common threshold suffices for all gcd classes of any positive modulus. -/
theorem middleThreshold_glue_gcd {Q : ℕ} (hQ : 0 < Q) {s : ℝ} (table : ℕ → ℝ)
    (hrows : ∀ g : ℕ, g ∣ Q → MiddleThreshold g s (table g)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (maximumSizeReal s n : ℝ) / n ≤ table (n.gcd Q) + ε := by
  classical
  intro ε hε
  let threshold (g : ℕ) := if hg : g ∣ Q then (hrows g hg ε hε).choose else 0
  refine ⟨(Finset.range (Q + 1)).sup threshold, ?_⟩
  intro n hn
  let g := n.gcd Q
  have hg : g ∣ Q := Nat.gcd_dvd_right ..
  have hmem : g ∈ Finset.range (Q + 1) :=
    Finset.mem_range_succ_iff.mpr (Nat.le_of_dvd hQ hg)
  have hbound : threshold g ≤ n := (Finset.le_sup hmem).trans hn
  rw [show threshold g = (hrows g hg ε hε).choose by simp [threshold, hg]] at hbound
  exact (hrows g hg ε hε).choose_spec n hbound (Nat.gcd_dvd_left ..)

/-- The middle table uses the modulus 60060. -/
theorem middleThreshold_glue_60060 {s : ℝ} (table : ℕ → ℝ)
    (hrows : ∀ g : ℕ, g ∣ 60060 → MiddleThreshold g s (table g)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (maximumSizeReal s n : ℝ) / n ≤ table (n.gcd 60060) + ε :=
  middleThreshold_glue_gcd (by decide) table hrows

end Erdos361
