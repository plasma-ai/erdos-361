module

public import Erdos361.Reciprocal.Definitions
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity

/-!
# A progression for the reflected prime-power count

The modulus determines how many candidates to take, while the bound
on the length of a residue sum determines how far above N they may go.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The same constant L works for differences from the prefix and
deficits after summing at most b members of the progression. -/
theorem outer_power_progression {q b k : ℕ} (hq : 0 < q) (hb : 2 ≤ b) (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ n in atTop, ∀ N : ℕ, b * N + n / k ≤ n →
      ∀ e : ℕ, e ≤ N → ∃ (X : ℕ) (C : Finset ℕ), C.card = 2 * q ∧
        b * X ≤ n ∧ n ≤ L * (n - b * X) ∧
        ∀ y ∈ C, N < y ∧ 2 * y < n ∧ y ≤ X ∧ y ≡ e [MOD q] ∧ n ≤ L * (y - e) := by
  let D := k * (2 * b + 1)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2 * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((2 * q + q * (2 * q)) * D)] with n hn
  intro N hN e he
  let m := n / D
  have hm : 2 * q + q * (2 * q) ≤ m := (Nat.le_div_iff_mul_le hD).mpr hn
  have hm0 : 0 < m := by omega
  have hscale : n ≤ 2 * D * m := by
    have := Nat.mod_add_div n D
    have hdm := Nat.le_mul_of_pos_right D hm0
    have hmod := Nat.mod_lt n hD
    rw [Nat.mul_assoc]
    change n ≤ 2 * (D * (n / D))
    unfold m at hdm
    omega
  let X := N + 2 * m
  have hroom : b * X + m ≤ n := by
    have h : (2 * b + 1) * m ≤ n / k := by
      apply (Nat.le_div_iff_mul_le hk).mpr
      rw [Nat.mul_comm _ k, ← Nat.mul_assoc]
      exact Nat.mul_div_le n D
    unfold X
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b 2]
    rw [Nat.succ_mul] at h
    omega
  let r := q - (N + m) % q
  let a := N + m + r + e % q
  let C := (Finset.range (2 * q)).image (fun i => a + q * i)
  refine ⟨X, C, ?_, by omega, hscale.trans (Nat.mul_le_mul_left _ (by omega)), ?_⟩
  · unfold C
    rw [Finset.card_image_of_injective _ (show Function.Injective
      (fun i : ℕ => a + q * i) from fun _ _ h =>
        Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)), Finset.card_range]
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  have hqi := Nat.mul_le_mul_left q (Finset.mem_range.mp hi).le
  have hr : r ≤ q := Nat.sub_le _ _
  have hres := Nat.mod_lt e hq
  have hl : N + m ≤ a + q * i := by unfold a; omega
  have hu : a + q * i ≤ X := by unfold a X; omega
  have h2 : 2 * (a + q * i) ≤ b * X := Nat.mul_le_mul hb hu
  refine ⟨by omega, by omega, hu, ?_, hscale.trans (Nat.mul_le_mul_left _ (by omega))⟩
  have hdiv : q ∣ N + m + r := by
    refine ⟨(N + m) / q + 1, ?_⟩
    rw [Nat.mul_succ]
    have := Nat.mod_add_div (N + m) q
    have := Nat.mod_lt (N + m) hq
    unfold r
    omega
  unfold a Nat.ModEq
  rw [Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add]
  simp

end Erdos361.Reciprocal
