module

public import Erdos361.UpperBound.Rows.T1.RankProfile
import Mathlib.Tactic.Linarith

/-! # From a saturated half-support to the U6 rank costs -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.Row10

open Certificates.Ranks

/-- Sort the positive nonzero labels of a saturated pair. Half-support omission bounds
their number, the physical rank words bound their minima, and packing bounds their mass. -/
theorem saturated_rank_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} {e : ℕ} [NeZero e] {b : ZMod e} (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n in U, 6 ∣ n) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1 / 2)
    (hgap : c < 1 / 2 + a) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (C : Finset (ZMod e)) (hC0 : 0 ∈ C) (hC : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ r ∈ C, LabelTail U S e r (1 / 2 - a)) :
    ∃ (m : ℕ) (z : ℕ → ℝ), m ≤ (e - 1) / 2 ∧
      (e : ℝ) * P c ≤ ((m : ℝ) + 1) * c - a - ∑ j ∈ Finset.Icc 1 m, z j ∧
      RankCosts 6 e m (1 / 2 + a) z := by
  apply T1.saturated_rank_profile_of_tail hP hn ha hac (by linarith) hgap (by linarith)
    hb C hC0 hC hmiss
  rwa [show 1 - (1 / 2 + a) = 1 / 2 - a by linarith]

end Erdos361.Row10
