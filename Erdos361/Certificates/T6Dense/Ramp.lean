module

public import Erdos361.Certificates.T6Dense.Sound
public import Erdos361.Certificates.Dense.Order11
public import Erdos361.Certificates.Dense.Order22
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The dense support objectives at both ends of the order-eleven ramp -/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

/-- At the left endpoint the ramp equals `3/56`. -/
def leftObjective (d : ℕ) : Objective :=
  ⟨NQ.ofFrac 83 280, NQ.nsmul d (NQ.ofFrac 3 56)⟩

/-- At the right endpoint the ramp equals `3/55`. -/
def rightObjective (d : ℕ) : Objective :=
  ⟨NQ.ofFrac 3 10, NQ.nsmul d (NQ.ofFrac 3 55)⟩

/-- The existing order-eleven duals pay both moving endpoint objectives. -/
theorem ramp11_ok : ∀ k,
    (levels11 k).all (certOK 11 1 (Kernel.wordBound 11) [leftObjective 11, rightObjective 11]) = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | _ + 4 => rfl

/-- The existing order-twenty-two duals pay both moving endpoint objectives. -/
theorem ramp22_ok : ∀ k,
    (levels22 k).all (certOK 22 2 (Kernel.wordBound 22) [leftObjective 22, rightObjective 22]) = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | 7 => by decide +kernel
  | _ + 8 => rfl

/-- The checked duals bound the nonzero width throughout the moving ramp. -/
theorem ramp_width {d b : ℕ} (hdb : d = 11 ∧ b = 1 ∨ d = 22 ∧ b = 2)
    {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E)
    (hex : ¬Exceptional d E) {w : ℕ → ℝ} (hw : WidthsHold d b E w)
    {s : ℝ} (hl : 83 / 280 ≤ s) (hr : s ≤ 3 / 10) :
    ((E.card : ℝ) + 1) * s ≤ d * ((3 * s - 3 / 10) / 11) + ∑ r ∈ E, w r := by
  have hends : ∀ {o}, o ∈ [leftObjective d, rightObjective d] →
      ((E.card : ℝ) + 1) * o.cutoff.val ≤ o.budget.val + ∑ r ∈ E, w r := by
    intro o ho
    rcases hdb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact objectives_of_levels (Kernel.val_wordBound (Or.inl rfl)) levels11 rfl
        levels11_grow ramp11_ok hE hadm hex hw ho
    · exact objectives_of_levels (Kernel.val_wordBound (Or.inr rfl)) levels22 rfl
        levels22_grow ramp22_ok hE hadm hex hw ho
  have hleft := hends (o := leftObjective d) (by simp)
  have hright := hends (o := rightObjective d) (by simp)
  norm_num [leftObjective, rightObjective, NQ.val_nsmul, NQ.val_ofFrac] at hleft hright
  by_cases hcoef : (E.card : ℝ) + 1 - d * (3 / 11) ≤ 0
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hcoef (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg (le_of_not_ge hcoef) (sub_nonneg.mpr hr)]

end Erdos361.Certificates.T6Dense
