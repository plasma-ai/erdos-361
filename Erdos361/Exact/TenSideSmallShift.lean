module

public import Erdos361.Exact.TenSideSmallData
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict reverse pairing on the order-thirteen ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Every opposite pair has the same sum of endpoints. A strict
bound on these pairs is strict for the whole nonempty prefix. -/
theorem ten_side_reverse (D : TenSideSmallData U S P a s) {K : ℕ} {c : ℝ}
    (hK : 0 < K) (hcs : c ≤ s) (hlo : ((K : ℝ) - 1) * a ≤ c)
    (hhi : c ≤ (K + 1) * a)
    (ht : ∀ u v : ℝ, 0 ≤ u → u ≤ s → 0 ≤ v → v ≤ s →
      u + v = 2 * c - ((K : ℝ) - 1) * a →
      windowMass P a u + windowMass P a v < 48 / 133 * a) :
    P c < K * (24 / 133) * a := by
  have hzero : P (c - K * a) = 0 :=
    profileZeroBelowScale _ S P a D.hP.toIsProfile D.hP.scale _ (by linarith)
  have hsum := T3.sum_windowMass_range P a c K
  rw [hzero, sub_zero] at hsum
  have hrev : ∑ i ∈ Finset.range K, windowMass P a (c - ((K - 1 - i : ℕ) : ℝ) * a) =
      ∑ i ∈ Finset.range K, windowMass P a (c - i * a) :=
    Finset.sum_range_reflect (fun i : ℕ => windowMass P a (c - i * a)) K
  have hb (i : ℕ) (hi : i < K) : 0 ≤ c - i * a ∧ c - i * a ≤ s := by
    have h : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
    have h₁ := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ K - 1 by linarith) D.ha
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) D.ha
    constructor <;> linarith
  have hp (i : ℕ) (hi : i ∈ Finset.range K) :
      windowMass P a (c - i * a) + windowMass P a (c - ((K - 1 - i : ℕ) : ℝ) * a) <
        48 / 133 * a := by
    have hi' := Finset.mem_range.mp hi
    obtain ⟨hu, hus⟩ := hb i hi'
    obtain ⟨hv, hvs⟩ := hb (K - 1 - i) (by omega)
    apply ht _ _ hu hus hv hvs
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have h := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK.ne') hp
  rw [Finset.sum_add_distrib, hrev, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith

/-- The full allocation and the allocation with a trimmed top
both have a strict saving. -/
theorem ten_side_low_shift (D : TenSideSmallData U S P a s)
    (ha : 0 < a) (hb : a ≤ 7 / 250)
    (ht : ∀ u v : ℝ, 0 ≤ u → u ≤ s → 0 ≤ v → v ≤ s → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v < 48 / 133 * a) :
    P s < min ((⌊s / a⌋₊ + 1) * (24 / 133) * a)
      (⌊s / a⌋₊ * (24 / 133) * a + max 0 (s - 1 / 6 - (3 * ⌊s / a⌋₊ - 2) * a / 6)) := by
  set K := ⌊s / a⌋₊
  have hK : 1 ≤ K := Nat.le_floor (by rw [le_div_iff₀ ha]; push_cast; linarith [D.hl])
  have hKs : (K : ℝ) * a ≤ s := (le_div_iff₀ ha).mp
    (Nat.floor_le (div_nonneg (by linarith [D.hl]) ha.le))
  have hsK : s < ((K : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hbudget : 3 * s + 2 * a ≤ 1 := by linarith [D.hu]
  refine lt_min ?_ ?_
  · have h := ten_side_reverse D (Nat.succ_pos K) le_rfl
      (by push_cast; linarith) (by push_cast; linarith)
      (fun u v hu hus hv hvs he => ht u v hu hus hv hvs (by push_cast at he; linarith))
    push_cast at h
    exact h
  · set d := max 0 (s - 1 / 6 - (3 * K - 2) * a / 6)
    have hd₀ : 0 ≤ d := le_max_left _ _
    have hd : s - 1 / 6 - (3 * K - 2) * a / 6 ≤ d := le_max_right _ _
    have hds : d ≤ s - ((K : ℝ) - 1) * a :=
      max_le (by linarith only [ha, hKs]) (by linarith only [ha, hKs, hbudget])
    have h := ten_side_reverse D hK (show s - d ≤ s by linarith)
      (by linarith) (by linarith)
      (fun u v hu hus hv hvs he => ht u v hu hus hv hvs (by linarith))
    linarith [profile_sub_le D.hP.toIsProfile (show s - d ≤ s by linarith)]

end Erdos361.Reciprocal
