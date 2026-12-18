module

public import Erdos361.UpperBound.Anchors.A1.Doubled
import Erdos361.UpperBound.Shared.PairCapAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Direct doubled-pair costs at the order-ten endpoint -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

/-- Normalize the target at order nine or thirteen. The one-letter
height condition already excludes the reflected tail labels. -/
theorem ten_side_high_pair_direct {e : ℕ} {b : ZMod e} {C L : Finset (ZMod e)}
    {lam : ZMod e → ℝ} (hdir : e = 9 ∨ e = 13) (hb : b ≠ 0)
    (h9 : e = 9 → ∃ x : ZMod e, b = 3 * x)
    (h0C : 0 ∈ C) (hCcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C) (h0 : 0 ∉ L)
    (hlam : ∀ x ∈ L, 327 / 5000 ≤ lam x ∧ lam x ≤ 67 / 220)
    (hheight : ∀ x y : ZMod e, x ∈ L → y ∈ L → ∀ h k : ℕ,
      b - h * x - k * y ∈ C → 1 / 2 + 327 / 5000 ≤ h * lam x + k * lam y) :
    (67 / 220 - 327 / 5000 + ∑ x ∈ L, (67 / 220 - lam x)) / e ≤ 3 / 55 := by
  classical
  have he3 : e ∈ ({9, 11, 13} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have he2 : e ∈ ({9, 13} : Finset ℕ) := by simpa using hdir
  obtain ⟨w, w', hww, hwb⟩ := Shared.exists_normalizingUnit e he3 b hb h9
  have hw'w : w' * w = 1 := by rw [mul_comm]; exact hww
  have hcancel (x : ZMod e) : w' * (w * x) = x := by rw [← mul_assoc, hw'w, one_mul]
  have hinj : Function.Injective (fun x : ZMod e => w * x) := fun x x' h => by
    rw [← hcancel x, ← hcancel x']
    exact congrArg (w' * ·) h
  have hback (y : ZMod e) (hy : y ∈ C.image (fun x => w * x)) : w' * y ∈ C := by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    rw [hcancel]
    exact hc
  have hshift (x y : ZMod e) (h k : ℕ) :
      w' * ((if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - h * (w * x) - k * (w * y)) =
        b - h * x - k * y := by
    rw [← hwb]
    linear_combination (b - h * x - k * y) * hw'w
  have hcert := A1.direct_real A1.doubledDirect e he2
    (C.image (fun x => w * x)) (L.image (fun x => w * x))
    (fun x => lam (w' * x)) (Finset.mem_image.mpr ⟨0, h0C, mul_zero w⟩)
    (by rw [Finset.card_image_of_injective _ hinj]; exact hCcard)
    (fun c₁ h₁ c₂ h₂ h => hmiss (Finset.mem_add.mpr
      ⟨_, hback c₁ h₁, _, hback c₂ h₂, by rw [← mul_add, h, ← hwb, hcancel]⟩))
    (fun hz => by
      obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp hz
      have := congrArg (w' * ·) hx0
      simp only [hcancel, mul_zero] at this
      exact h0 (this ▸ hx))
    (fun y hy hC => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hc := hback _ hC
      have hs := hshift x 0 1 0
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero] at hs
      rw [hs] at hc
      have hh := hheight x x hx hx 1 0 (by simpa using hc)
      norm_num at hh
      linarith [(hlam x hx).2])
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hcancel]
      exact hlam x hx)
    (fun y hy h h1 _ hC => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hC' := hback _ hC
      have := hshift x 0 h 0
      simp only [Nat.cast_zero, zero_mul, sub_zero] at this
      rw [this] at hC'
      have := hheight x x hx hx h 0 (by simpa using hC')
      rw [hcancel]
      simpa using this)
    (fun y hy y' hy' _ h k _ _ _ hC => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
      have hC' := hback _ hC
      rw [hshift] at hC'
      rw [hcancel, hcancel]
      exact hheight x x' hx hx' h k hC')
  rw [Finset.sum_image fun x _ x' _ h => hinj h] at hcert
  simp only [hcancel] at hcert
  exact hcert

end Erdos361.Reciprocal
