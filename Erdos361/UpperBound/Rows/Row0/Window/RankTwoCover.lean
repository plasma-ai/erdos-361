module

public import Erdos361.UpperBound.Rows.Row0.Window.HalfFiber
import Erdos361.UpperBound.Rows.Row0.GapWord
import Erdos361.UpperBound.Rows.Row3.PurePower
import Mathlib.Tactic.Abel

/-! # Covers from consecutive multiples in a projected window -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

/-- Every label outside some half interval has its reflection in the word set. -/
def WordCover {e : ℕ} (B : Finset (ZMod e)) (b : ZMod e) (j : ℕ) : Prop :=
  ∃ u v : ZMod e, u ≠ 0 ∧ ∀ r : ZMod e, e ≤ 2 * (r * u + v).val → b - r ∈ j • B

theorem affine_of_word {e j : ℕ} {B : Finset (ZMod e)} {b : ZMod e}
    {good : ZMod e → ZMod e → Prop} (hcov : WordCover B b (j + 2))
    (ha : ∀ α β, good α β) : AffineCover B b j good := by
  obtain ⟨u, v, hu, hcov⟩ := hcov
  refine ⟨u, v, hu, fun r hr => ?_⟩
  have hm := hcov r hr
  rw [add_nsmul, two_nsmul] at hm
  obtain ⟨z, hz, y, hy, heq⟩ := Finset.mem_add.mp hm
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.mp hy
  exact ⟨α, hα, β, hβ, ha α β, by rwa [← heq, add_sub_cancel_right]⟩

theorem affine_of_word_zero {e j : ℕ} {B : Finset (ZMod e)} {b : ZMod e}
    {good : ZMod e → ZMod e → Prop} (hcov : WordCover B b (j + 1))
    (h0 : 0 ∈ B) (ha : ∀ α, good α 0) : AffineCover B b j good := by
  obtain ⟨u, v, hu, hcov⟩ := hcov
  refine ⟨u, v, hu, fun r hr => ?_⟩
  have hm := hcov r hr
  rw [succ_nsmul] at hm
  obtain ⟨z, hz, α, hα, heq⟩ := Finset.mem_add.mp hm
  exact ⟨α, hα, 0, h0, ha α, by rwa [← heq, add_zero, add_sub_cancel_right]⟩

private theorem multiple_of_pair {e k : ℕ} {B : Finset (ZMod e)} {v x : ZMod e}
    (hv : B.erase 0 = {v}) (hx : x ∈ k • B) : ∃ u, u * v = x := by
  induction k generalizing x with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at hx
    exact ⟨0, by rw [hx, zero_mul]⟩
  | succ k ih =>
    rw [succ_nsmul] at hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨u, hu⟩ := ih ha
    by_cases h : y = 0
    · exact ⟨u, by rw [h, add_zero, hu]⟩
    have hy' : y = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_erase.mpr ⟨h, hy⟩)
    exact ⟨u + 1, by rw [add_mul, one_mul, hu, hy']⟩

/-- Rank two gives a generator. Its first half of multiples has a short complement. -/
theorem wordCover_two {e h j : ℕ} [NeZero e] {B : Finset (ZMod e)}
    (he : 8 ≤ e) (hj : j = e / 2 - 1) (hcard : B.card = 2) (h0 : 0 ∈ B)
    (hs : e < 2 * h) (hgrow : h * B.card ≤ (h • B).card + (h - 1)) (b : ZMod e) :
    WordCover B b j := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp
    (show (B.erase 0).card = 1 by rw [Finset.card_erase_of_mem h0, hcard])
  have hvB : v ∈ B := Finset.mem_of_mem_erase (by rw [hv]; simp)
  have hone := mem_add_power_of_growth hgrow hgrow (by rw [hcard]; omega) 1
  obtain ⟨u, hu⟩ := multiple_of_pair hv hone
  have hu₀ : u ≠ 0 := by
    intro h
    have h' : ((1 : ℕ) : ZMod e) = 0 := by simpa [h] using hu.symm
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 e).mp h')
    omega
  refine ⟨-u, b * u - (↑(j + 1 : ℕ)), neg_ne_zero.mpr hu₀, ?_⟩
  intro r hr
  rw [show r * -u + (b * u - (↑(j + 1 : ℕ))) = (b - r) * u - (↑(j + 1 : ℕ)) by ring] at hr
  let a := (b - r) * u
  have hval : a.val ≤ j := by
    by_contra! h
    have hcast : a - (↑(j + 1 : ℕ)) = ((a.val - (j + 1) : ℕ) : ZMod e) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    change e ≤ 2 * (a - (↑(j + 1 : ℕ))).val at hr
    have := ZMod.val_lt a
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hr
    omega
  have hm := Row3.natCast_mul_mem_nsmul h0 hvB hval
  rwa [ZMod.natCast_zmod_val, show a * v = b - r by unfold a; rw [mul_assoc, hu, mul_one]] at hm

end Erdos361.Row0
