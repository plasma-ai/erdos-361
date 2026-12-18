module

public import Erdos361.Certificates.A15Powers.Supports

/-! # Arithmetic data for the strengthened sixfold cap -/

@[expose] public section

namespace Erdos361.Certificates.A15Powers

/-- The orders and input ranks above `7/40` after the rounded half-word bound. -/
def boostRanks : List (ℕ × ℕ) :=
  [(9, 2), (11, 2), (16, 3), (17, 3), (22, 4), (27, 5),
    (33, 6), (34, 6), (39, 7), (45, 8), (51, 9), (57, 10)]

/-- The orders for which just the four-, five-, and sixfold tail ranks suffice. -/
def boostIntegralRanks : List (ℕ × ℕ) :=
  [(33, 6), (34, 6), (39, 7), (45, 8), (51, 9), (57, 10)]

/-- The boost sample cap is `3/10 - 5 * (267/10000) = 333/2000`. -/
def boostGate (e b r : ℕ) : Gate :=
  ⟨e, b, 6, e, NQ.ofFrac 267 10000, NQ.ofFrac 27 1000,
    NQ.ofFrac (80 + 14 * e - 80 * r) 40, NQ.ofFrac 921 3080,
    NQ.ofFrac (53 * e) 1000, some (NQ.ofFrac 333 2000)⟩

private def boostPairNumerics (p : ℕ × ℕ) : Prop :=
  let g := boostGate p.1 0 p.2
  g.pair.val = 2 - (2 * (p.2 : ℚ) - (7 / 20 : ℚ) * p.1) ∧
    1 ≤ g.pair.val ∧ g.pair.val ≤ 2

private instance (p : ℕ × ℕ) : Decidable (boostPairNumerics p) := by
  unfold boostPairNumerics
  infer_instance

private theorem boostPairNumerics_checked :
    boostRanks.all (fun p => decide (boostPairNumerics p)) = true := by decide +kernel

/-- The fixed rational pair credit is the actual occupancy credit for every
exceptional rank. -/
theorem boostPair_eq {e b r : ℕ} (hr : (e, r) ∈ boostRanks) :
    (boostGate e b r).pair.val = 2 - (2 * (r : ℚ) - (7 / 20 : ℚ) * e) ∧
      1 ≤ (boostGate e b r).pair.val ∧ (boostGate e b r).pair.val ≤ 2 := by
  have h : decide (boostPairNumerics (e, r)) = true :=
    List.all_eq_true.mp boostPairNumerics_checked (e, r) hr
  exact of_decide_eq_true h

private def boostIntegralNumerics (p : ℕ × ℕ) : Prop :=
  let g := boostGate p.1 0 p.2
  let A := g.scaleLo.val
  let S := g.cutoff.val
  let f4 := 1 - (height g 4).val
  let f5 := 1 - (height g 5).val
  let f6 := 1 - (height g 6).val
  let r : ℚ := p.2
  S ≤ f4 ∧ f5 ≤ S ∧ f6 ≤ f5 ∧ A ≤ f6 ∧
    (p.1 : ℚ) * (S - A) - (4 * (r - 1) + 1) * (S - f5) -
      (5 * (r - 1) + 1) * (f5 - f6) - (6 * (r - 1) + 1) * (f6 - A)
        ≤ (53 / 1000 : ℚ) * p.1

private instance (p : ℕ × ℕ) : Decidable (boostIntegralNumerics p) := by
  unfold boostIntegralNumerics
  infer_instance

private theorem boostIntegralNumerics_checked :
    boostIntegralRanks.all (fun p => decide (boostIntegralNumerics p)) = true := by decide +kernel

/-- The three nested tail-rank charges leave normalized width at most
`53/1000` for the six larger orders. -/
theorem boostIntegral_bound {e r : ℕ} (hr : (e, r) ∈ boostIntegralRanks) :
    let g := boostGate e 0 r
    let A := g.scaleLo.val
    let S := g.cutoff.val
    let f4 := 1 - (height g 4).val
    let f5 := 1 - (height g 5).val
    let f6 := 1 - (height g 6).val
    S ≤ f4 ∧ f5 ≤ S ∧ f6 ≤ f5 ∧ A ≤ f6 ∧
      (e : ℚ) * (S - A) - (4 * ((r : ℚ) - 1) + 1) * (S - f5) -
        (5 * ((r : ℚ) - 1) + 1) * (f5 - f6) - (6 * ((r : ℚ) - 1) + 1) * (f6 - A)
          ≤ (53 / 1000 : ℚ) * e := by
  have h : decide (boostIntegralNumerics (e, r)) = true :=
    List.all_eq_true.mp boostIntegralNumerics_checked (e, r) hr
  exact of_decide_eq_true h

end Erdos361.Certificates.A15Powers
