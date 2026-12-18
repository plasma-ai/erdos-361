module

public import Erdos361.Certificates.A15Powers.HighSeven
public import Erdos361.Certificates.T5bSeven.Data

/-! # Rational bounds for the fourth-slot sevenfold gate on the 420 class -/

@[expose] public section

namespace Erdos361.Certificates.T5bSeven

open A15Powers

/-- The pair credit of every retained rank, as for `A15Powers.sevenGate`. -/
theorem pair_eq {e b r : ℕ} (hr : (e, r) ∈ sevenRanks) :
    (seven420 e b r).pair.val = 2 - (2 * (r : ℚ) - (1 / 3 : ℚ) * e) ∧
      1 ≤ (seven420 e b r).pair.val ∧ (seven420 e b r).pair.val ≤ 2 :=
  sevenPair_eq (b := b) hr

private def integralNumerics (p : ℕ × ℕ) : Prop :=
  let g := seven420 p.1 0 p.2
  let A := g.scaleLo.val
  let S := g.cutoff.val
  let f6 := 1 - (height g 6).val
  let f7 := 1 - (height g 7).val
  let r : ℚ := p.2
  S ≤ f6 ∧ f7 ≤ S ∧ A ≤ f7 ∧
    (p.1 : ℚ) * (S - A) - (6 * (r - 1) + 1) * (S - f7) -
      (7 * (r - 1) + 1) * (f7 - A) ≤ (3 / 55 : ℚ) * p.1

private instance (p : ℕ × ℕ) : Decidable (integralNumerics p) := by
  unfold integralNumerics
  infer_instance

private theorem integral_checked :
    sevenIntegralRanks.all (fun p => decide (integralNumerics p)) = true := by decide +kernel

/-- The nested sixfold and sevenfold tail ranks in each of the three larger orders keep the
score at the cutoff `7/23` at most `3/55`. -/
theorem integral_bound {e r : ℕ} (hr : (e, r) ∈ sevenIntegralRanks) :
    let g := seven420 e 0 r
    let A := g.scaleLo.val
    let S := g.cutoff.val
    let f6 := 1 - (height g 6).val
    let f7 := 1 - (height g 7).val
    S ≤ f6 ∧ f7 ≤ S ∧ A ≤ f7 ∧
      (e : ℚ) * (S - A) - (6 * ((r : ℚ) - 1) + 1) * (S - f7) -
        (7 * ((r : ℚ) - 1) + 1) * (f7 - A) ≤ (3 / 55 : ℚ) * e := by
  have h : decide (integralNumerics (e, r)) = true :=
    List.all_eq_true.mp integral_checked (e, r) hr
  exact of_decide_eq_true h

/-- Every order-11 support omitting the normalized target has total width at most the
gate's total, `11 · 5078/94875`. -/
theorem eleven_score {u : ℕ} (hu : 0 < u) (hu' : u < 11) (hmiss : 1 ∉ power 11 [0, u] 7)
    {w : ℕ → ℝ} (hw : WidthRows (seven420 11 1 2) [0, u] w) :
    ((List.range 11).map w).sum ≤ ((seven420 11 1 2).total.val : ℝ) :=
  supportScore_sound (eleven_checked ⟨u, hu'⟩ hu hmiss) hw

end Erdos361.Certificates.T5bSeven
