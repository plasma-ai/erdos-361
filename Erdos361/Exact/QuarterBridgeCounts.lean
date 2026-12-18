module

public import Erdos361.Exact.QuarterBridgeTransfer
import Erdos361.Exact.QuarterBridgeRank
import Erdos361.Exact.QuarterBridgeBands
import Erdos361.Exact.OuterPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The exceptional order-seven counts

The least prefix used for the reflected bound ends one site
below 3n/7. Removing that site changes no multiple of four.
-/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

set_option maxHeartbeats 600000 in
theorem quarter_bridge_sevenths (hc : QuarterBridgeControl (3 / 7)) :
    ∀ᶠ n : ℕ in atTop, 210 ∣ n → ¬ 4 ∣ n →
      maximumSizeReal (3 / 7) n = 3 * n / 28 + 3 ∧
      maximumSizeReal (4 / 7) n = n / 2 - 3 * n / 7 + 3 * n / 28 + 2 := by
  filter_upwards [quarter_bridge_stability hc (10 ^ 10), eventually_ge_atTop (10 ^ 10)]
    with n h hn
  intro hd h4
  obtain ⟨hw, hw'⟩ := quarter_bridge_witnesses hd h4 (by omega)
  have h14 := (by decide : 14 ∣ 210).trans hd
  have h2 := (by decide : 2 ∣ 14).trans h14
  specialize h hd h4
  clear hd
  have hlow : ⌊(3 : ℝ) / 7 * n⌋₊ = 3 * n / 7 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (3 * n) 7
  have hhigh : ⌊(4 : ℝ) / 7 * n⌋₊ = 4 * n / 7 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (4 * n) 7
  unfold maximumSizeReal
  rw [hlow, hhigh]
  have hD : 1200 ≤ n / 100000 := by omega
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) hw
    intro A hA ha
    by_contra! hbad
    rcases h A hA ha (by omega) with hm | hh
    · have := four_upper h2 h4 (by omega) (by omega) hA ha hm
      omega
    have hl := quarter_bridge_local h14 hA (by omega) ha hD (by omega)
    exact hbad.not_ge (quarter_bridge_upper (D := n / 100000) h14 (by omega) (by omega) ha hl)
  · refine le_antisymm (intervalMaximumSize_le ?_) hw'
    intro A hA ha
    by_contra! hbad
    have hsub : A ⊆ Icc 1 (n - (3 * n / 7 - 1) - 1) := by
      rwa [show n - (3 * n / 7 - 1) - 1 = 4 * n / 7 by omega]
    have hp := outer_pairs (N := 3 * n / 7 - 1) (by omega) hsub ha
    have hav (N : ℕ) : Avoids (A ∩ Icc 1 N) n := fun B hb =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans inter_subset_left))
    rcases h _ (inter_subset_right.trans (Icc_subset_Icc le_rfl (Nat.sub_le _ 1)))
      (hav (3 * n / 7 - 1)) (by omega) with hm | hholes
    · have hm' : FourDense (3 * n / 7 - 1) n (A ∩ Icc 1 (3 * n / 7 - 1)) := by
        unfold FourDense multiplesInInterval at hm ⊢
        rwa [show (3 * n / 7 - 1) / 4 = 3 * n / 7 / 4 by omega]
      have := four_upper_high h2 h4 (by omega) (by omega) hsub ha hm'
      omega
    have hl (N : ℕ) (hlo : 3 * n / 7 - 1 ≤ N) (hhi : N ≤ 3 * n / 7) :=
      quarter_bridge_local h14 (N := N) (A := A ∩ Icc 1 N) inter_subset_right (by omega)
        (hav N) hD (by
          have hle : A ∩ Icc 1 (3 * n / 7 - 1) ⊆ A ∩ Icc 1 N :=
            subset_inter inter_subset_left (inter_subset_right.trans (Icc_subset_Icc le_rfl hlo))
          have := card_le_card (sdiff_subset_sdiff (Subset.refl (Ioc (n / 8) (n / 7))) hle)
          omega)
    by_cases he : 4 * n / 7 ∈ A
    · exact hbad.not_ge (quarter_bridge_end h14 (D := n / 100000) (by omega) (by omega)
        ha he hA (hl _ le_rfl (Nat.sub_le _ _)))
    have hA' : A ⊆ Icc 1 (n - 3 * n / 7 - 1) := by
      intro x hx
      have := mem_Icc.mp (hA hx)
      have : x ≠ 4 * n / 7 := fun e => he (e ▸ hx)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    exact hbad.not_ge (quarter_bridge_upper_high (N := 3 * n / 7) (D := n / 100000) h14
      (by omega) (by omega) ha (by omega) hA' (hl _ (Nat.sub_le _ _) le_rfl))

set_option maxHeartbeats 800000 in
theorem quarter_bridge_counts {s : ℝ} (hl : 5 / 12 ≤ s) (hu : s < 4 / 9)
    (hc : QuarterBridgeControl s) :
    ∀ᶠ n : ℕ in atTop, 210 ∣ n → ¬ 4 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ / 4 + 2 + (if s = 3 / 7 then 1 else 0) ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + N / 4 + (if s = 3 / 7 then 1 else 0) := by
  by_cases he : s = 3 / 7
  · subst s
    filter_upwards [quarter_bridge_sevenths hc, eventually_ge_atTop 210] with n h hn
    intro hd h4
    obtain ⟨h₁, h₂⟩ := h hd h4
    have hlow : ⌊(3 : ℝ) / 7 * n⌋₊ = 3 * n / 7 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (3 * n) 7
    have hhigh : ⌊(4 : ℝ) / 7 * n⌋₊ = 4 * n / 7 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (4 * n) 7
    simp only [show (1 : ℝ) - 3 / 7 = 4 / 7 by norm_num, hlow, hhigh, h₁, h₂, ite_true]
    have h14 := (by decide : 14 ∣ 210).trans hd
    clear hd
    omega
  simp only [he]
  exact four_real_of_control (by decide) (by linarith) (by linarith)
    (quarter_bridge_regular hl hu hc he)

end Erdos361.Reciprocal
