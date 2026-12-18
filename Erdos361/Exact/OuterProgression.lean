module

public import Erdos361.Reciprocal.Definitions
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity

/-!
# A progression beyond the complementary prefix

Use the margin n / k to fit two blocks of length m above N. The second
block supplies 2q terms in any prescribed residue. Each term is at least
m above the prefix, and even q - 1 such terms leave a deficit of at least m.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A block of candidates for the smaller members of complementary pairs.
The same constant L works for both applications of dense completion. -/
theorem outer_progression {q k : ℕ} (hq : 3 ≤ q) (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ n in atTop, ∀ N : ℕ, (q - 1) * N + n / k ≤ n →
      ∀ e : ℕ, e ≤ N → ∃ (X : ℕ) (C : Finset ℕ), C.card = 2 * q ∧
        (q - 1) * X ≤ n ∧ n ≤ L * (n - (q - 1) * X) ∧
        ∀ y ∈ C, N < y ∧ 2 * y < n ∧ y ≤ X ∧ y ≡ e [MOD q] ∧ n ≤ L * (y - e) := by
  have hq0 : 0 < q := by omega
  let D := k * (2 * q)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2 * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((2 * q + q * (2 * q)) * D)] with n hn
  intro N hN e he
  let m := n / D
  have hm : 2 * q + q * (2 * q) ≤ m := (Nat.le_div_iff_mul_le hD).mpr hn
  have hm0 : 0 < m := by omega
  have hscale : n ≤ 2 * D * m := by
    have h := Nat.mod_add_div n D
    have hdm := Nat.le_mul_of_pos_right D hm0
    have hmod := Nat.mod_lt n hD
    rw [Nat.mul_assoc]
    change n ≤ 2 * (D * (n / D))
    unfold m at hdm
    omega
  let X := N + 2 * m
  have hroom : (q - 1) * X + m ≤ n := by
    have h : 2 * q * m ≤ n / k := by
      apply (Nat.le_div_iff_mul_le hk).mpr
      rw [Nat.mul_comm _ k, ← Nat.mul_assoc]
      exact Nat.mul_div_le n D
    unfold X
    rw [Nat.mul_add, ← Nat.mul_assoc]
    rw [show 2 * q = (q - 1) * 2 + 2 by omega, Nat.add_mul] at h
    omega
  let r := q - (N + m) % q
  let a := N + m + r + e % q
  let C := (Finset.range (2 * q)).image (fun i => a + q * i)
  refine ⟨X, C, ?_, by omega, hscale.trans (Nat.mul_le_mul_left _ (by omega)), ?_⟩
  · unfold C
    rw [Finset.card_image_of_injective _ (show Function.Injective
      (fun i : ℕ => a + q * i) from fun _ _ h =>
        Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_left_cancel h)), Finset.card_range]
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  have hqi := Nat.mul_le_mul_left q (Finset.mem_range.mp hi).le
  have hr : r ≤ q := Nat.sub_le _ _
  have hres := Nat.mod_lt e hq0
  have hl : N + m ≤ a + q * i := by unfold a; omega
  have hu : a + q * i ≤ X := by unfold a X; omega
  have h2 : 2 * (a + q * i) ≤ (q - 1) * X := Nat.mul_le_mul (by omega) hu
  refine ⟨by omega, by omega, hu, ?_, hscale.trans (Nat.mul_le_mul_left _ (by omega))⟩
  have hdiv : q ∣ N + m + r := by
    refine ⟨(N + m) / q + 1, ?_⟩
    rw [Nat.mul_succ]
    have := Nat.mod_add_div (N + m) q
    have := Nat.mod_lt (N + m) hq0
    unfold r
    omega
  unfold a Nat.ModEq
  rw [Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add]
  simp

end Erdos361.Reciprocal
