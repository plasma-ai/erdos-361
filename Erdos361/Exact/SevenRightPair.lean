module

public import Erdos361.UpperBound.General.Labels
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Pair closure for full labels to the right of the order-seven join -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- Translation by `x` sends members of label `j` through `E - x` into label `i + j`
through `E`. The remaining members occupy a single residue in an interval of length `x`. -/
private theorem translated_label_card {S : AddSubmonoid ℕ} {d E x : ℕ} (hd : 0 < d)
    {i : ZMod d} (hx : x ∈ labelMembers S E d i) (j : ZMod d) :
    d * (labelMembers S E d j).card ≤ d * (labelMembers S E d (i + j)).card + x + d := by
  let A := labelMembers S E d j
  let low := A.filter (fun z => x + z ≤ E)
  let high := A.filter (fun z => ¬ x + z ≤ E)
  obtain ⟨_, hxE, hxS, hxi⟩ := mem_labelMembers.mp hx
  have hlow : low.card ≤ (labelMembers S E d (i + j)).card := by
    refine card_le_card_of_injOn (fun z => x + z) ?_ (fun _ _ _ _ h => Nat.add_left_cancel h)
    intro z hz
    obtain ⟨hzA, hzE⟩ := mem_filter.mp hz
    obtain ⟨hz0, _, hzS, hzj⟩ := mem_labelMembers.mp hzA
    exact mem_labelMembers.mpr ⟨hz0.trans (Nat.le_add_left _ _), hzE, S.add_mem hxS hzS,
      by rw [Nat.cast_add, hxi, hzj]⟩
  have hhigh := card_mul_le_of_same_label (lo := E - x) (hi := E) hd high j fun z hz => by
    obtain ⟨hzA, hzE⟩ := mem_filter.mp hz
    obtain ⟨_, hle, _, hzj⟩ := mem_labelMembers.mp hzA
    exact ⟨by omega, hle, hzj⟩
  have hsplit : low.card + high.card = A.card := card_filter_add_card_filter_not _
  change d * A.card ≤ _
  rw [← hsplit, Nat.mul_add]
  have := Nat.mul_le_mul_left d hlow
  omega

/-- If the second label is full and the sum label is vacant, the sum of the two
minima reaches the cutoff. -/
theorem seven_right_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d : ℕ} {μ lam : ZMod d → ℝ} (hP : StandingProfile U S P a)
    (hL : LabelProfile U S s d μ lam) (hd : 0 < d)
    (i j : ZMod d) (hi : 0 < μ i) (hfull : lam j + μ j = s)
    (hzero : μ (i + j) = 0) : s ≤ lam i + lam j := by
  obtain ⟨x, hx, hlim⟩ := hL.least i hi
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left hP.le_atTop
  have hmass : μ j ≤ μ (i + j) + lam i + 0 := by
    apply le_of_tendsto_of_tendsto (hL.mass j) (((hL.mass (i + j)).add hlim).add hsmall)
    filter_upwards [hx] with n hn
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast translated_label_card hd hn.1 j)
      (Nat.cast_nonneg n)
  linarith

end Erdos361.Reciprocal
