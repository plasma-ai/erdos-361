module

public import Erdos361.Exact.OuterLowTopsLayer
import Erdos361.Exact.OuterLowTopsRank
import Erdos361.Exact.OuterLowTopsSixteen
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Full zero classes at bounded low-band orders -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At the join, sparsity at every proper missing quotient leaves a deficit
in class zero. The smallest order uses short words in place of the rank sum. -/
theorem outer_low_tops_deficit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {k d : ℕ} [NeZero d] (D : OuterLowData U S P a t k)
    (hl : 16 ≤ d) (hu : d < 44) (he : ¬ (k = 9 ∧ d = 17))
    (hd : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n)
    (hsparse : OuterLowSparseBelow U S t d) {μ z : ZMod d → ℝ} (hL : LabelProfile U S t d μ z) :
    t ≠ bandJoin k ∨ μ 0 < t := by
  by_cases ht : t = bandJoin k
  swap
  · exact Or.inl ht
  subst t
  right
  have ht : 0 < bandJoin k := by unfold bandJoin bandBaseline; positivity
  have ha : 0 ≤ a := ge_of_tendsto' D.hP.scale fun _ => by positivity
  have hd0 := NeZero.pos d
  have hcap (r : ZMod d) := labelMass_le_width hd0 D.hP ht.le hL r
  by_contra! hm
  have ha₀ : a = 0 := by
    rcases le_max_iff.mp (hcap 0) with h | h <;> linarith
  have hle (r : ZMod d) : μ r ≤ bandJoin k := by
    simpa only [ha₀, sub_zero, max_eq_right ht.le] using hcap r
  have hz := (hle 0).antisymm hm
  have hx := hd.mono fun _ h => h.1
  have htail : LabelTail U S d 0 0 := by
    intro ε hε
    have h := zero_labelTail D.hP hd0 ht.le D.hs hx hL (by linarith)
      (show 0 < ε / 2 by linarith)
    simpa [hz, add_halves] using h (ε / 2) (by linarith)
  rcases hl.eq_or_lt with h | hl'
  · subst d
    exact outer_low_tops_sixteen D rfl hd htail
  obtain ⟨b, hb⟩ := eventually_targetLabel U d
  have hlt := outer_low_tops_rank D.hk D.hk' hl' hu he μ (labelMass_nonneg hL) hle
    (fun _ hh => outer_low_tops_layer D ht ha₀ hx htail hsparse hL hb (by have := D.hk; omega))
  rw [sum_labelMass D.hP.toIsProfile hL] at hlt
  have hbase : bandBaseline k ≤ P (bandJoin k) := by
    have h := D.hm
    rw [bandJoin, mul_div_cancel_left₀ _ (by positivity : (k : ℝ) + 3 ≠ 0)] at h
    exact h
  exact hlt.not_ge (mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg d))

end Erdos361.Reciprocal
