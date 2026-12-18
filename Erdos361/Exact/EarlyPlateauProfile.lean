module

public import Erdos361.Exact.EarlyPlateauData
import Erdos361.Exact.EarlyPlateauLarge
import Erdos361.Exact.EarlyPlateauMid
import Erdos361.Exact.EarlyPlateauSmall
import Erdos361.Exact.FirstPlateauLarge
import Mathlib.Tactic.Linarith

/-! # Classifying the first plateau through the order-seven endpoint -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A small minimum forces the order-seven class at the endpoint.
Otherwise the first interval above one fifth is full. -/
theorem early_plateau_profile {s : ℝ} (hl : 1 / 4 < s) (hu : s ≤ 31 / 120)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hm : P s = 1 / 20) : EarlyPlateauShape U S P s := by
  rcases le_or_gt a (1 / 30) with ha | ha
  · exact Or.inr (early_plateau_small hP hd hl hu hm ha)
  rcases le_or_gt a (11 / 120) with hb | hb
  · exact (early_plateau_mid hP hd hl hu hm ha hb).elim
  rcases lt_or_ge a (1 / 5) with hc | hc
  · exact (early_plateau_large hP hd hl hu hm hb hc).elim
  exact Or.inl (first_plateau_large hP hl.le (by linarith) hc hm)

end Erdos361.Reciprocal
