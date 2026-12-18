module

public import Erdos361.Certificates.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Checker for the corners of the row 19 conductor comparisons

For each guarded quotient order `e`, each number `k` of surviving nonzero labels, both
branches of the zero label `max (s - D/2) (D/2)` and each corner of
`[2/9, 19/80] × [0, 1/4]` in `(s, D)`, the conductor bound
`max (s - D/2) (D/2) + k s - (1 - D) R_e(k)` lies below `e (3 s/11 - 3/110)`. Every term is
moved to the side where it is nonnegative, so the comparison uses only `NQ`. -/

@[expose] public section

namespace Erdos361.Certificates.T4Conductor

/-- The rank coefficient: `k/4` at order eight, `k/6` at order nine, and the triangular prime
bound `k (k + 1) / (2 (e - 1))` otherwise. -/
def rankQ (e k : ℕ) : NQ :=
  cond (Nat.beq e 8) (NQ.ofFrac k 4)
    (cond (Nat.beq e 9) (NQ.ofFrac k 6)
      (NQ.ofFrac (Nat.mul k (Nat.succ k)) (Nat.mul 2 (Nat.sub e 1))))

/-- The largest number of surviving nonzero labels. -/
def top (e : ℕ) : ℕ :=
  cond (Nat.beq e 8) 2 (cond (Nat.beq e 9) 1 (Nat.sub e 1))

/-- Both zero-label branches at the corner `(s, D)`. -/
def cornerOK (e k : ℕ) (s D : NQ) : Bool :=
  let R := rankQ e k
  let left := NQ.add (NQ.mul D R) (NQ.add (NQ.nsmul k s) (NQ.ofFrac (Nat.mul 3 e) 110))
  let right := NQ.add R (NQ.mul (NQ.ofFrac (Nat.mul 3 e) 11) s)
  NQ.le (NQ.add s left) (NQ.add right (NQ.divNat D 2)) &&
    NQ.le (NQ.add (NQ.divNat D 2) left) right

/-- All ranks at all four corners of `[s₀, s₁] × [0, D₁]`. -/
def cornersOK (e : ℕ) (s₀ s₁ D₁ : NQ) : Bool :=
  (List.range (top e + 1)).all fun k =>
    cornerOK e k s₀ (NQ.ofNat 0) && cornerOK e k s₀ D₁ && cornerOK e k s₁ (NQ.ofNat 0) &&
      cornerOK e k s₁ D₁

/-- The value of the rank coefficient. -/
theorem rankQ_val (e k : ℕ) (he : 2 ≤ e) :
    (rankQ e k).val = if e = 8 then (k : ℚ) / 4 else if e = 9 then (k : ℚ) / 6 else
      (k : ℚ) * ((k : ℚ) + 1) / (2 * ((e : ℚ) - 1)) := by
  unfold rankQ
  by_cases h8 : e = 8
  · subst h8
    simp [NQ.val_ofFrac _ (by norm_num : 0 < 4)]
  by_cases h9 : e = 9
  · subst h9
    simp [NQ.val_ofFrac _ (by norm_num : 0 < 6)]
  have h8' : Nat.beq e 8 = false := by
    cases h : Nat.beq e 8
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) h8
  have h9' : Nat.beq e 9 = false := by
    cases h : Nat.beq e 9
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) h9
  simp only [h8', h9', Bool.cond_false, Nat.mul_eq, Nat.sub_eq, Nat.succ_eq_add_one]
  rw [NQ.val_ofFrac _ (by omega : 0 < 2 * (e - 1))]
  simp only [h8, h9, ↓reduceIte]
  push_cast [Nat.cast_sub (by omega : 1 ≤ e)]
  ring

/-- A checked corner gives both branches of the real comparison there. -/
theorem cornerOK_sound {e k : ℕ} {s D : NQ} (h : cornerOK e k s D = true) :
    s.val - D.val / 2 + k * s.val - (1 - D.val) * (rankQ e k).val ≤
        e * (3 / 11 * s.val - 3 / 110) ∧
      D.val / 2 + k * s.val - (1 - D.val) * (rankQ e k).val ≤ e * (3 / 11 * s.val - 3 / 110) := by
  simp only [cornerOK, Bool.and_eq_true, NQ.le_iff, NQ.val_add, NQ.val_mul, NQ.val_nsmul,
    NQ.val_divNat, NQ.val_ofFrac _ (by norm_num : 0 < 110), NQ.val_ofFrac _ (by norm_num : 0 < 11),
    Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat] at h
  obtain ⟨h₁, h₂⟩ := h
  constructor <;> linarith

end Erdos361.Certificates.T4Conductor
