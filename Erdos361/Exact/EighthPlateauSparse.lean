module

public import Erdos361.Exact.EighthPlateauData
public import Erdos361.UpperBound.Rows.Row17.Reverse
import Erdos361.Exact.EighthPlateauGap
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Rows.Row17.Conductor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The retained-prefix bound at and above three eighths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.Row17Dense

/-- An excess forces a tail of multiples starting by one eighth.
The zero class would then occupy more than half its sites through
the cutoff, contradicting reflection in the gap. -/
theorem eighth_plateau_sparse {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s) :
    Row17.SparsePrefix P (2 / 5) := by
  intro t hl hu
  by_contra! hex
  have h60 : ∀ᶠ n in U, 60 ∣ n := D.hS.mono fun _ h => (by decide : 60 ∣ 420).trans h.1
  obtain ⟨d, hd, hd', _, ht⟩ := Row17.densePrefix_tail D.hP h60 hl hu hex
  have hc : ceiling d ≤ 1 / 8 := by
    have h₁ : (7 : ℝ) ≤ d := by exact_mod_cast hd
    have h₂ : (d : ℝ) ≤ 20 := by exact_mod_cast hd'
    have h₃ : 1679 / (1600 * (d : ℝ)) ≤ 3 / 20 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    unfold ceiling
    linarith
  have htail : LabelTail U S d 0 (1 / 8) := by
    intro ε hε
    simpa only [add_sub_cancel] using ht (1 / 8 + ε - ceiling d) (by linarith)
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith [D.hl]) d
  have hzero := (le_max_right _ _).trans
    (labelTail_lowerWidth D.hP.le_atTop hL (by omega) (by norm_num) htail)
  linarith [D.hl, eighth_plateau_gap D hL 0]

end Erdos361.Reciprocal
