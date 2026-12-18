module

public import Erdos361.Certificates.A15Powers.Sound

/-! # Rational tail bounds for the seventh power in the second high strip -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

/-- Ranks of a strict seventh-window violation after the aperiodic word bound. -/
def sevenRanks : List (ℕ × ℕ) := [(9, 2), (11, 2), (16, 3), (17, 3), (23, 4)]

/-- The orders for which the sixfold and sevenfold tail ranks suffice. -/
def sevenIntegralRanks : List (ℕ × ℕ) := [(16, 3), (17, 3), (23, 4)]

/-- The common sample is bounded by `921/3080 - 3/20 = 459/3080`. -/
def sevenGate (e b r : ℕ) : Gate :=
  ⟨e, b, 7, e, NQ.ofFrac 1 20, NQ.ofFrac 1223 23100,
    NQ.ofFrac (6 + e - 6 * r) 3, NQ.ofFrac 921 3080,
    NQ.ofFrac 2591 4620, some (NQ.ofFrac 459 3080)⟩

private def pairNumerics (p : ℕ × ℕ) : Prop :=
  let g := sevenGate p.1 0 p.2
  g.pair.val = 2 - (2 * (p.2 : ℚ) - (1 / 3 : ℚ) * p.1) ∧
    1 ≤ g.pair.val ∧ g.pair.val ≤ 2

private instance (p : ℕ × ℕ) : Decidable (pairNumerics p) := by
  unfold pairNumerics
  infer_instance

private theorem pair_checked :
    sevenRanks.all (fun p => decide (pairNumerics p)) = true := by decide +kernel

/-- The exact pair credit for every retained seventh-power rank. -/
theorem sevenPair_eq {e b r : ℕ} (hr : (e, r) ∈ sevenRanks) :
    (sevenGate e b r).pair.val = 2 - (2 * (r : ℚ) - (1 / 3 : ℚ) * e) ∧
      1 ≤ (sevenGate e b r).pair.val ∧ (sevenGate e b r).pair.val ≤ 2 := by
  have h : decide (pairNumerics (e, r)) = true := List.all_eq_true.mp pair_checked (e, r) hr
  exact of_decide_eq_true h

private def integralNumerics (p : ℕ × ℕ) : Prop :=
  let g := sevenGate p.1 0 p.2
  let A := g.scaleLo.val
  let S := g.cutoff.val
  let f6 := 1 - (height g 6).val
  let f7 := 1 - (height g 7).val
  let r : ℚ := p.2
  S ≤ f6 ∧ f7 ≤ S ∧ A ≤ f7 ∧
    (p.1 : ℚ) * (S - A) - (6 * (r - 1) + 1) * (S - f7) -
      (7 * (r - 1) + 1) * (f7 - A) ≤ (3 / 56 : ℚ) * p.1

private instance (p : ℕ × ℕ) : Decidable (integralNumerics p) := by
  unfold integralNumerics
  infer_instance

private theorem integral_checked :
    sevenIntegralRanks.all (fun p => decide (integralNumerics p)) = true := by decide +kernel

/-- The nested sixfold and sevenfold tail ranks in each of the three larger orders. -/
theorem sevenIntegral_bound {e r : ℕ} (hr : (e, r) ∈ sevenIntegralRanks) :
    let g := sevenGate e 0 r
    let A := g.scaleLo.val
    let S := g.cutoff.val
    let f6 := 1 - (height g 6).val
    let f7 := 1 - (height g 7).val
    S ≤ f6 ∧ f7 ≤ S ∧ A ≤ f7 ∧
      (e : ℚ) * (S - A) - (6 * ((r : ℚ) - 1) + 1) * (S - f7) -
        (7 * ((r : ℚ) - 1) + 1) * (f7 - A) ≤ (3 / 56 : ℚ) * e := by
  have h : decide (integralNumerics (e, r)) = true := List.all_eq_true.mp integral_checked (e, r) hr
  exact of_decide_eq_true h

/-- The optimal floor and symmetric witnesses for each of the three order-11 supports. -/
def sevenElevenChoices : ℕ → List Choice
  | 5 => [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨4, 1, 0⟩, ⟨3, 2, 0⟩, ⟨8, 1, 0⟩,
      ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨2, 2, 0⟩, ⟨3, 3, 0⟩]
  | 7 => [⟨8, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨6, 1, 0⟩, ⟨2, 3, 0⟩, ⟨2, 1, 0⟩,
      ⟨2, 2, 0⟩, ⟨7, 1, 0⟩, ⟨2, 2, 0⟩, ⟨2, 1, 0⟩, ⟨2, 2, 0⟩]
  | 10 => [⟨0, 0, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨2, 1, 0⟩, ⟨3, 1, 0⟩, ⟨4, 1, 0⟩,
      ⟨2, 2, 0⟩, ⟨2, 2, 0⟩, ⟨4, 2, 0⟩, ⟨2, 4, 5⟩, ⟨0, 0, 10⟩]
  | _ => []

private theorem eleven_checked : ∀ u : Fin 11, 0 < u.val → 1 ∉ power 11 [0, u.val] 7 →
    supportScoreOK (sevenGate 11 1 2) [0, u.val] (sevenElevenChoices u.val) = true := by
  decide +kernel

/-- Every order-11 support omitting the normalized seventh-power target has
total width at most `2591/4620`. -/
theorem sevenEleven_score {u : ℕ} (hu : 0 < u) (hu' : u < 11)
    (hmiss : 1 ∉ power 11 [0, u] 7) {w : ℕ → ℝ}
    (hw : WidthRows (sevenGate 11 1 2) [0, u] w) :
    ((List.range 11).map w).sum ≤ ((sevenGate 11 1 2).total.val : ℝ) :=
  supportScore_sound (eleven_checked ⟨u, hu'⟩ hu hmiss) hw

end Erdos361.Certificates.A15Powers
