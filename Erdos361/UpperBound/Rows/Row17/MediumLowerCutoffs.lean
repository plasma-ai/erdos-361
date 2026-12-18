module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Integer cutoffs and projected masses in the lower middle band -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row17

/-- The actual least period and the ordered lower-medium cutoffs. The common trim
of the middle window preserves both four-slot budgets. -/
structure LowerCutoffs (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (a τ : ℝ) where
  /-- Actual period as a function of the target. -/
  x : ℕ → ℕ
  /-- Top cutoff. -/
  T₀ : ℕ → ℕ
  /-- Middle cutoff. -/
  T₁ : ℕ → ℕ
  /-- Bottom cutoff. -/
  T₂ : ℕ → ℕ
  /-- Shorter top cutoff used only to charge a hitting triple. -/
  C : ℕ → ℕ
  least : ∀ n, x n = leastPositive (S n)
  period : IsActualPeriod U S x a
  nested : ∀ n, C n ≤ T₀ n ∧ T₂ n ≤ T₁ n ∧ T₁ n ≤ T₀ n
  budgets : ∀ᶠ n in U, T₀ n ≤ n ∧ 3 * C n < n + x n ∧
    4 * T₁ n < n + x n ∧ 2 * T₀ n + T₁ n < n + x n ∧ 2 * (T₀ n + T₂ n) < n + x n
  /-- The middle cutoff converges to the specified physical window endpoint. -/
  scale₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 (τ - a))
  mass₀ : Tendsto (fun n => ((rowResidues (S n) (x n) (T₀ n)).card : ℝ) / n)
    U (𝓝 (windowMass P a τ))
  mass₁ : Tendsto (fun n => ((rowResidues (S n) (x n) (T₁ n)).card : ℝ) / n)
    U (𝓝 (windowMass P a (τ - a)))
  mass₂ : Tendsto (fun n => ((rowResidues (S n) (x n) (T₂ n)).card : ℝ) / n)
    U (𝓝 (windowMass P a (τ - 2 * a)))
  bottomWidth : Tendsto (fun n => (((T₂ n - x n : ℕ) : ℝ) / n))
    U (𝓝 (max 0 (τ - 3 * a)))
  shortWidth : Tendsto (fun n => (((T₀ n - C n : ℕ) : ℝ) / n))
    U (𝓝 (max 0 (τ - (1 + a) / 3)))

private theorem cast_sub_div_eq_max (u v n : ℕ) :
    (((u - v : ℕ) : ℝ) / n) = max 0 ((u : ℝ) / n - (v : ℝ) / n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases h : v ≤ u
  · rw [Nat.cast_sub h, sub_div, max_eq_right (sub_nonneg.mpr
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hn))]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_div,
      max_eq_left (sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge h)) hn))]

private theorem floorThird_limit {l : Filter ℕ} {x : ℕ → ℕ} {a : ℝ}
    (hl : l ≤ atTop) (hx : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a)) :
    Tendsto (fun n => ((((n + x n - 1) / 3 : ℕ) : ℝ) / n)) l (𝓝 ((1 + a) / 3)) := by
  have hn : ∀ᶠ n in l, 0 < n := hl (eventually_gt_atTop 0)
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_const_nhds.congr' (hn.mono fun n h => (div_self (Nat.cast_ne_zero.mpr h.ne')).symm)
  have hlim : Tendsto (fun n : ℕ => (((n : ℝ) / n) + (x n : ℝ) / n) / 3) l (𝓝 ((1 + a) / 3)) :=
    (hone.add hx).div_const 3
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mono_left hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.sub herr) hlim ?_ ?_
  · filter_upwards [hn] with n hn₀
    have hFloor : n + x n ≤ 3 * ((n + x n - 1) / 3) + 3 := by omega
    have hR : (n : ℝ) + x n ≤ 3 * (((n + x n - 1) / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast hFloor
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hd := div_le_div_of_nonneg_right hR hnR.le
    simp only [add_div, mul_div_assoc] at hd
    rw [show (3 : ℝ) / n = 3 * (1 / n) by ring] at hd
    have hN : 0 ≤ (1 : ℝ) / n := div_nonneg zero_le_one hnR.le
    change ((n : ℝ) / n + (x n : ℝ) / n) / 3 - 2 / n ≤ _
    rw [show (2 : ℝ) / n = 2 * (1 / n) by ring]
    linarith only [hd, hN]
  · filter_upwards [hn] with n hn₀
    have hFloor : 3 * ((n + x n - 1) / 3) ≤ n + x n := by omega
    have hR : 3 * (((n + x n - 1) / 3 : ℕ) : ℝ) ≤ (n : ℝ) + x n := by exact_mod_cast hFloor
    rw [← add_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3), mul_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hR (Nat.cast_nonneg n)

/-- Budgeted medium cutoffs yield a single trimmed middle window and its two period translates. -/
theorem exists_mediumCutoffs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a τ : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hτ₀ : 3 * a ≤ τ) (hτ₁ : τ < 1)
    (hb : 4 * (τ - a) ≤ 1 + a) (hm : 3 * τ < 1 + 2 * a) : Nonempty (LowerCutoffs U S P a τ) := by
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hY := hx.tendsto
  have hn : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_const_nhds.congr' (hn.mono fun n h => (div_self (Nat.cast_ne_zero.mpr h.ne')).symm)
  obtain ⟨T, _, hlim, hbud, hnested, _⟩ := Shared.inwardTrim U S P x a id 1 4
    (fun _ => τ - a) hP.toIsProfile hx hone (by linarith only [ha])
    (fun _ => by linarith only [hτ₀, ha]) (by simp [nsmul_eq_mul]; linarith only [hb])
  let T₁ := T 0
  let T₀ (n : ℕ) := T₁ n + x n
  let T₂ (n : ℕ) := T₁ n - x n
  let C (n : ℕ) := min (T₀ n) ((n + x n - 1) / 3)
  have h₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 (τ - a)) := hlim 0
  have h₀ : Tendsto (fun n => (T₀ n : ℝ) / n) U (𝓝 τ) := by
    simpa [T₀, Nat.cast_add, add_div] using h₁.add hY
  have h₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 (τ - 2 * a)) := by
    have hlim := (tendsto_const_nhds (x := (0 : ℝ))).max (h₁.sub hY)
    have h : τ - a - a = τ - 2 * a := by linarith
    rw [h, max_eq_right (by linarith only [hτ₀, ha] : 0 ≤ τ - 2 * a)] at hlim
    exact hlim.congr fun n => (cast_sub_div_eq_max (T₁ n) (x n) n).symm
  have hTw : Tendsto (fun n => (((T₂ n - x n : ℕ) : ℝ) / n)) U (𝓝 (max 0 (τ - 3 * a))) := by
    have hlim := (tendsto_const_nhds (x := (0 : ℝ))).max (h₂.sub hY)
    rw [show τ - 2 * a - a = τ - 3 * a by linarith] at hlim
    exact hlim.congr fun n => (cast_sub_div_eq_max (T₂ n) (x n) n).symm
  have hC : Tendsto (fun n => (C n : ℝ) / n) U (𝓝 (min τ ((1 + a) / 3))) := by
    have hC := h₀.min (floorThird_limit hP.le_atTop hY)
    exact hC.congr fun n => by
      dsimp [C]
      rw [Nat.cast_min, ← min_div_div_right (Nat.cast_nonneg n)]
  have hshort : Tendsto (fun n => (((T₀ n - C n : ℕ) : ℝ) / n))
      U (𝓝 (max 0 (τ - (1 + a) / 3))) := by
    have hlim := (tendsto_const_nhds (x := (0 : ℝ))).max (h₀.sub hC)
    have heq : max 0 (τ - min τ ((1 + a) / 3)) = max 0 (τ - (1 + a) / 3) := by
      rcases le_total τ ((1 + a) / 3) with h | h
      · rw [min_eq_left h, sub_self, max_self, max_eq_left (sub_nonpos.mpr h)]
      · rw [min_eq_right h]
    rw [heq] at hlim
    exact hlim.congr fun n => (cast_sub_div_eq_max (T₀ n) (C n) n).symm
  have hT (i : Fin 4) (n : ℕ) : T i n = T₁ n :=
    le_antisymm (hnested i 0 le_rfl n) (hnested 0 i le_rfl n)
  have hFour : ∀ᶠ n in U, 4 * T₁ n < n + x n := by
    filter_upwards [hbud] with n hb
    simp only [hT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, id_eq] at hb
    omega
  have hTop : ∀ᶠ n in U, (T₀ n : ℝ) / n < (n : ℝ) / n :=
    h₀.eventually_lt hone (by linarith only [hτ₁])
  have hT₁x : ∀ᶠ n in U, (x n : ℝ) / n < (T₁ n : ℝ) / n :=
    hY.eventually_lt h₁ (by linarith only [hτ₀, ha])
  have hmixed : ∀ᶠ n in U,
      2 * ((T₀ n : ℝ) / n) + (T₁ n : ℝ) / n < (n : ℝ) / n + (x n : ℝ) / n :=
    ((h₀.const_mul 2).add h₁).eventually_lt (hone.add hY) (by linarith only [hm])
  have hb_all : ∀ᶠ n in U, T₀ n ≤ n ∧ 3 * C n < n + x n ∧
      4 * T₁ n < n + x n ∧ 2 * T₀ n + T₁ n < n + x n ∧ 2 * (T₀ n + T₂ n) < n + x n := by
    filter_upwards [hn, hFour, hTop, hT₁x, hmixed] with n hn₀ hf ht hx' hm
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hTn : T₀ n ≤ n := (Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hnR).mp ht)).le
    have hxt : x n ≤ T₁ n := (Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hnR).mp hx')).le
    have hM : 2 * T₀ n + T₁ n < n + x n := by
      rw [← mul_div_assoc, ← add_div, ← add_div, div_lt_div_iff_of_pos_right hnR] at hm
      exact_mod_cast hm
    refine ⟨hTn, ?_, hf, hM, ?_⟩
    · have hc : C n ≤ (n + x n - 1) / 3 := min_le_right _ _
      omega
    · dsimp [T₀, T₂]
      omega
  refine ⟨⟨x, T₀, T₁, T₂, C, fun _ => rfl, hx, ?_, hb_all, h₁, ?_, ?_, ?_, hTw, hshort⟩⟩
  · intro n
    exact ⟨min_le_left _ _, Nat.sub_le _ _, Nat.le_add_right _ _⟩
  · exact Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₀ τ h₀
  · exact Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₁ (τ - a) h₁
  · exact Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₂ (τ - 2 * a) h₂

/-- The lower-band cutoffs meet the common medium-window budgets. -/
theorem exists_lowerCutoffs {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a τ : ℝ}
    (hP : StandingProfile U S P a) (ha : 1 / 10 ≤ a) (hτ₀ : 3 * a ≤ τ)
    (hτ₁ : τ ≤ 3 / 8) : Nonempty (LowerCutoffs U S P a τ) :=
  exists_mediumCutoffs hP (by linarith) hτ₀ (by linarith) (by linarith) (by linarith)

end Erdos361.Row17
