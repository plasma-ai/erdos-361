module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.UpperBound.Rows.Row26.TripledEight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding order eight at the first scales of the longer plateau -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The full zero class starts one period above the cutoff. At these
scales the reflected count gives a strict bound on the prefix. -/
theorem two_band_small_first_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a B : ℝ} (D : TwoBandTerminal U S P a B)
    (hB : B = 921 / 3080) (hu : a ≤ 181 / 27720)
    (hev : ∀ᶠ n in U, 8 ∣ leastPositive (S n) ∧
      ∀ y : ℕ, ⌊B * n⌋₊ + leastPositive (S n) ≤ y → (y : ZMod 8) = 0 → y ∈ S n) : False := by
  let H (n : ℕ) := ⌊B * n⌋₊ + leastPositive (S n)
  have hgap : ∀ᶠ n : ℕ in U, 2 * ⌊B * n⌋₊ + H n ≤ n ∧
      4 * ⌊(1 / 4 : ℝ) * n⌋₊ + 2 * leastPositive (S n) + H n ≤ n + 2 * ⌊B * n⌋₊ := by
    filter_upwards [D.hP.scale.eventually (gt_mem_nhds (by linarith : a < 1 / 100)),
      D.hP.le_atTop (eventually_gt_atTop 0)] with n hx hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hx' := (div_lt_iff₀ hn').mp hx
    have hT := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ B) hn'.le)
    have hL := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hn'.le)
    have h₁ : 3 * ⌊B * n⌋₊ + leastPositive (S n) ≤ n := by
      exact_mod_cast (show (3 : ℝ) * ⌊B * n⌋₊ + leastPositive (S n) ≤ n by
        rw [hB] at hT ⊢
        linarith only [hT, hx', hn'])
    have h₂ : 3 * leastPositive (S n) ≤ ⌊B * n⌋₊ := by
      apply Nat.le_floor
      rw [hB]
      push_cast
      linarith only [hx', hn']
    have h₃ : 4 * ⌊(1 / 4 : ℝ) * n⌋₊ ≤ n := by
      exact_mod_cast (show (4 : ℝ) * ⌊(1 / 4 : ℝ) * n⌋₊ ≤ n by linarith only [hL])
    dsimp only [H]
    omega
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := by
    filter_upwards [D.hP.omits, D.hS, hev, hgap] with n hom hn ht hg
    have h₈ : ¬ 8 ∣ n := fun h =>
      hom (ht.2 n ((Nat.le_add_left _ _).trans hg.1) ((ZMod.natCast_eq_zero_iff n 8).mpr h))
    have h₄ := (by decide : 4 ∣ 420).trans hn.1
    rw [← ZMod.natCast_mod n 8, show n % 8 = 4 by omega]
    norm_num
  have h := Row26.profile_le_of_zeroTail D.hP (by linarith : 1 / 4 ≤ B)
    (D.hS.mono fun _ h => h.2) (hev.mono fun _ h => (ZMod.natCast_eq_zero_iff _ _).mpr h.1)
    hb hgap (hev.mono fun _ h => h.2)
  linarith only [D.hm, hB, h]

end Erdos361.Reciprocal
