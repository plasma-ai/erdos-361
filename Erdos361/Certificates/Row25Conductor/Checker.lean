module

public import Erdos361.Certificates.T4Conductor.Checker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Checker for the corners of the row 25 conductor comparisons

For each guarded quotient order `e`, each number `k` of surviving nonzero labels, both
branches of the zero label `max (s - D/2) (D/2)` and each corner of `[s₀, s₁] × [0, D₁]` in
`(s, D)`, the conductor bound `max (s - D/2) (D/2) + k s - (1 - D) R_e(k)` lies below
`e (3 s/13 - 1/52)`. The rank coefficient `R_e(k)` and the largest rank are those of row 19
(`T4Conductor.rankQ`, `T4Conductor.top`). Every term is moved to the side where it is
nonnegative, so the comparison uses only `NQ`. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Conductor

open T4Conductor (rankQ top)

/-- Both zero-label branches at the corner `(s, D)`. -/
def cornerOK (e k : ℕ) (s D : NQ) : Bool :=
  let R := rankQ e k
  let left := NQ.add (NQ.mul D R) (NQ.add (NQ.nsmul k s) (NQ.ofFrac e 52))
  let right := NQ.add R (NQ.mul (NQ.ofFrac (Nat.mul 3 e) 13) s)
  NQ.le (NQ.add s left) (NQ.add right (NQ.divNat D 2)) &&
    NQ.le (NQ.add (NQ.divNat D 2) left) right

/-- All ranks at all four corners of `[s₀, s₁] × [0, D₁]`. -/
def cornersOK (e : ℕ) (s₀ s₁ D₁ : NQ) : Bool :=
  (List.range (top e + 1)).all fun k =>
    cornerOK e k s₀ (NQ.ofNat 0) && cornerOK e k s₀ D₁ && cornerOK e k s₁ (NQ.ofNat 0) &&
      cornerOK e k s₁ D₁

/-- A checked corner gives both branches of the real comparison there. -/
theorem cornerOK_sound {e k : ℕ} {s D : NQ} (h : cornerOK e k s D = true) :
    s.val - D.val / 2 + k * s.val - (1 - D.val) * (rankQ e k).val ≤
        e * (3 / 13 * s.val - 1 / 52) ∧
      D.val / 2 + k * s.val - (1 - D.val) * (rankQ e k).val ≤ e * (3 / 13 * s.val - 1 / 52) := by
  simp only [cornerOK, Bool.and_eq_true, NQ.le_iff, NQ.val_add, NQ.val_mul, NQ.val_nsmul,
    NQ.val_divNat, NQ.val_ofFrac _ (by norm_num : 0 < 52), NQ.val_ofFrac _ (by norm_num : 0 < 13),
    Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at h
  obtain ⟨h₁, h₂⟩ := h
  constructor <;> linarith

end Erdos361.Certificates.Row25Conductor
