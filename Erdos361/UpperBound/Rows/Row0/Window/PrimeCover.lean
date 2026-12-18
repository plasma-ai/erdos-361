module

public import Erdos361.UpperBound.Rows.Row0.Window.PrimeStructure
public import Erdos361.UpperBound.Rows.Row0.Window.HalfFiber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

/-! # Consecutive covered residues for a prime-order progression -/

@[expose] public section

open scoped Pointwise
open Vosper

namespace Erdos361.Row0

variable {e : ℕ}

private theorem ap_word {B : Finset (ZMod e)} {a d : ZMod e} {l : ℕ}
    (hB : B = apSegment a d (l + 1)) (k : ℕ) :
    k • B = apSegment (k • a) d (k * l + 1) := by
  induction k with
  | zero =>
    simp [apSegment, Finset.singleton_zero]
  | succ k ih =>
    rw [succ_nsmul, ih, hB, apSegment_add_apSegment _ _ _ (by omega) (by omega),
      succ_nsmul, Nat.succ_mul]
    congr 1
    omega

/-- Half a period of consecutive hits, with any nonzero step, gives an affine cover. -/
private theorem cover_from_hits [Fact e.Prime] {B : Finset (ZMod e)} {b a d : ZMod e}
    {k : ℕ} {good : ZMod e → ZMod e → Prop} (hd : d ≠ 0)
    (hhit : ∀ i : ℕ, i < e / 2 → ∃ α ∈ B, ∃ β ∈ B, good α β ∧
      a + i • d - (α + β) ∈ k • B) : AffineCover B b k good := by
  refine ⟨-d⁻¹, (b - a) * d⁻¹ - (↑(e / 2 : ℕ)), neg_ne_zero.mpr (inv_ne_zero hd), ?_⟩
  intro r hr
  let y := (b - r - a) * d⁻¹
  have hval : y.val < e / 2 := by
    by_contra! h
    have hcast : r * -d⁻¹ + ((b - a) * d⁻¹ - (↑(e / 2 : ℕ))) =
        ((y.val - e / 2 : ℕ) : ZMod e) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
      unfold y
      ring
    have := ZMod.val_lt y
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hr
    omega
  have heq : a + y.val • d = b - r := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    unfold y
    rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
    abel
  simpa only [heq] using hhit y.val hval

/-- Reserve the two endpoints of the progression when the pair must be distinct. -/
theorem prime_affine_cover [Fact e.Prime] {B : Finset (ZMod e)} {a d b : ZMod e}
    {h k l c : ℕ} (hB : B = apSegment a d (l + 1)) (hd : d ≠ 0) (hl : 2 ≤ l)
    (hle : l < e) (hc : c ≤ 1) (hfull : c = 0 → 2 * h * B.card ≤ 2 * e + h)
    (hspan : 2 * c + e / 2 ≤ (k + 2) * l + 1) :
    AffineCover B b k (fun α β => α ≠ β ∨ α = 0 ∨ 2 * h * B.card ≤ 2 * e + h) := by
  apply cover_from_hits (a := (k + 2) • a + c • d) hd
  intro i hi
  rw [Nat.add_mul] at hspan
  let s := min (2 * l - c) (c + i)
  let x := s - l
  let y := min s l
  let z := c + i - s
  have hx : x < l + 1 := by unfold x s; omega
  have hy : y < l + 1 := by unfold y; omega
  have hz : z < k * l + 1 := by unfold z s; omega
  have hsum : c + i = z + (x + y) := by unfold z x y s; omega
  have hmem (j : ℕ) (hj : j < l + 1) : a + j • d ∈ B := by
    rw [hB]
    exact mem_apSegment.mpr ⟨j, hj, rfl⟩
  refine ⟨_, hmem x hx, _, hmem y hy, ?_, ?_⟩
  · by_cases h : c = 0
    · exact Or.inr (Or.inr (hfull h))
    left
    intro heq
    have heq' := add_left_cancel heq
    rw [nsmul_eq_mul, nsmul_eq_mul] at heq'
    have := congrArg ZMod.val (mul_right_cancel₀ hd heq')
    rw [ZMod.val_natCast_of_lt (by omega : x < e), ZMod.val_natCast_of_lt (by omega : y < e)] at this
    unfold x y s at this
    omega
  · rw [ap_word hB]
    refine mem_apSegment.mpr ⟨z, hz, ?_⟩
    rw [add_nsmul, two_nsmul, add_assoc (_ + (a + a)) (c • d), ← add_nsmul, hsum,
      add_nsmul, add_nsmul]
    abel

end Erdos361.Row0
