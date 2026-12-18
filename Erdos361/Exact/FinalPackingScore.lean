module

public import Erdos361.Exact.FinalPackingReports
public import Erdos361.Exact.FinalPackingUpper
import Erdos361.Exact.FinalPackingGates
import Mathlib.Tactic.Linarith

/-! # Upper packing score at equality -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A point above the X7 reduction supplies a donor and a report valid at every lower
bound on the donor top. The same witnesses work at the boundary of the gap. -/
theorem final_packing_score (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (haβ : a ≤ (24 * s - 7) / 33) (haMax : a ≤ 27 / 250)
    (heq : P s = (5 * s - 1) / 11) (habove : AboveX7 a s) :
    ∃ (D : UpperPackingDonor U S P a s)
      (R : UpperPackingReports U S P a s ((5 * s - 1) / 11) ((24 * s - 7) / 33)),
      ∀ b ≤ D.top, (5 * s - 1) / 11 ≤ 13 * P (s - 3 * a) / 16 +
        3 * (a + max R.d₁ R.d₂) / 4 + 3 * R.upper / 16 + packingTrimCost s a b := by
  obtain ⟨G, h8⟩ := final_packing_gates hs₀ hs₁.le haβ haMax habove
  obtain ⟨-, hgap, hf, hstrict⟩ :=
    final_packing_upper_floor hP h420 hs₀ hs₁ haβ heq habove
  have hp := hstrict.trans_le hf
  obtain ⟨D⟩ := upperPacking_donor hP G.positive G.four (by linarith [G.four])
  obtain ⟨R, hR⟩ := final_packing_reports hP h420 G h8 heq hf hp hgap
  exact ⟨D, R, hR D⟩


end Erdos361.Reciprocal
