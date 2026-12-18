module

public import Vosper.AP
import Mathlib.Tactic.Abel
import Vosper.Theorem

/-! # Vosper's theorem for one set, and the progressions it produces -/

@[expose] public section

open scoped Pointwise
open Finset Vosper

namespace Erdos361

variable {p : ℕ}

/-- **Vosper's theorem for one set.** If `C ⊆ ℤ/p` has at least two elements and its double
has the Cauchy–Davenport size `2|C| - 1 ≤ p - 2`, then `C` is an arithmetic progression with
a nonzero step. -/
theorem vosper_self (hp : p.Prime) {C : Finset (ZMod p)} (hC : 2 ≤ #C)
    (heq : #(C + C) = 2 * #C - 1) (hsmall : #(C + C) + 2 ≤ p) :
    ∃ a d : ZMod p, d ≠ 0 ∧ C = apSegment a d #C := by
  obtain ⟨a, -, d, hd, hCa, -⟩ := vosper hp hC hC (by omega) hsmall
  exact ⟨a, d, hd, hCa⟩

/-- Multiplying a progression by `u` multiplies its first term and its step by `u`. With
`u = d⁻¹` this normalizes a step `d ≠ 0` to one. -/
theorem image_mul_apSegment (u a d : ZMod p) (n : ℕ) :
    (apSegment a d n).image (u * ·) = apSegment (u * a) (u * d) n := by
  simp [apSegment, image_image, Function.comp_def, mul_add, mul_left_comm]

/-- Reflecting a progression of `n ≥ 1` terms through `c` gives the progression of the same
step that starts at `c` minus the last term. -/
theorem image_sub_apSegment (c a d : ZMod p) {n : ℕ} (hn : 1 ≤ n) :
    (apSegment a d n).image (c - ·) = apSegment (c - (a + (n - 1) • d)) d n := by
  ext x
  simp only [mem_image, mem_apSegment]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨n - 1 - i, by omega, ?_⟩
    have hsplit : (n - 1) • d = (n - 1 - i) • d + i • d := by
      rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    abel
  · rintro ⟨i, hi, rfl⟩
    refine ⟨a + (n - 1 - i) • d, ⟨n - 1 - i, by omega, rfl⟩, ?_⟩
    have hsplit : (n - 1) • d = (n - 1 - i) • d + i • d := by
      rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    abel

/-- Two progressions with the same step and `m, n ≥ 1` terms add to the progression of
`m + n - 1` terms with that step. -/
theorem apSegment_add_apSegment (a b d : ZMod p) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    apSegment a d m + apSegment b d n = apSegment (a + b) d (m + n - 1) := by
  ext x
  simp only [mem_add, mem_apSegment]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, z, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨i + j, by omega, ?_⟩
    rw [add_nsmul]
    abel
  · rintro ⟨k, hk, rfl⟩
    by_cases hkm : k < m
    · exact ⟨a + k • d, ⟨k, hkm, rfl⟩, b, ⟨0, by omega, by simp⟩, by abel⟩
    · refine ⟨a + (m - 1) • d, ⟨m - 1, by omega, rfl⟩,
        b + (k - (m - 1)) • d, ⟨k - (m - 1), by omega, rfl⟩, ?_⟩
      have hsplit : k • d = (m - 1) • d + (k - (m - 1)) • d := by
        rw [← add_nsmul, Nat.add_sub_cancel' (by omega)]
      rw [hsplit]
      abel

/-- In `ℤ/p` the complement of a progression of `n ≤ p` terms and step `d ≠ 0` is the
progression of the other `p - n` terms with step `d`, which starts right after the last term. -/
theorem compl_apSegment [NeZero p] (hp : p.Prime) {a d : ZMod p} (hd : d ≠ 0) {n : ℕ}
    (hn : n ≤ p) : univ \ apSegment a d n = apSegment (a + n • d) d (p - n) := by
  have hfull : apSegment a d p = univ :=
    eq_univ_of_card _ (by rw [card_apSegment hp hd le_rfl, ZMod.card])
  ext x
  simp only [mem_sdiff, mem_univ, true_and, mem_apSegment]
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_apSegment.mp (hfull ▸ mem_univ x)
    have hni : n ≤ i := by
      by_contra hin
      exact hx ⟨i, by omega, rfl⟩
    refine ⟨i - n, by omega, ?_⟩
    rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' hni]
  · rintro ⟨j, hj, rfl⟩ ⟨i, hi, hij⟩
    rw [add_assoc, ← add_nsmul] at hij
    have := injOn_apSegment hp hd le_rfl (a := a) (mem_range.mpr (by omega : n + j < p))
      (mem_range.mpr (by omega : i < p)) hij
    omega

end Erdos361
