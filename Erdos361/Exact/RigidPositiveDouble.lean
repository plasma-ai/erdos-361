module

public import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Doubling after removing zero

The double sumset of the positive prefix misses every positive member
strictly below twice its least element. Adding zero to the prefix
recovers all those members.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

private theorem positive_double_card (S : AddSubmonoid ℕ) (E : ℕ) :
    let C := prefixMembers S E
    (C + C).card + semigroupPrefixCard S (min E (2 * leastPositive S - 1)) ≤
      (insert 0 C + insert 0 C).card := by
  let C := prefixMembers S E
  let D := prefixMembers S (min E (2 * leastPositive S - 1))
  have hdisj : Disjoint (C + C) D := by
    rw [Finset.disjoint_left]
    intro z hz hzD
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    have hx' := leastPositive_le_of_mem_prefixMembers hx
    have hy' := leastPositive_le_of_mem_prefixMembers hy
    have h := (mem_prefixMembers.mp hzD).1
    omega
  have hsub : (C + C) ∪ D ⊆ insert 0 C + insert 0 C := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp h
      exact Finset.mem_add.mpr ⟨x, Finset.mem_insert_of_mem hx,
        y, Finset.mem_insert_of_mem hy, rfl⟩
    · obtain ⟨⟨hz₁, hz₂⟩, hzS⟩ := mem_prefixMembers.mp h
      have hzC : z ∈ C := mem_prefixMembers.mpr ⟨⟨hz₁, hz₂.trans (min_le_left ..)⟩, hzS⟩
      exact Finset.mem_add.mpr ⟨z, Finset.mem_insert_of_mem hzC, 0,
        Finset.mem_insert_self .., add_zero z⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at h
  exact h

/-- When positive mass lies below twice the minimum scale, removing zero
gives a strict saving from the limiting tripling bound. -/
theorem positive_double {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a) (hc : 0 < c) (hm : 0 < P c)
    (htrim : 0 < P (min c (2 * a)))
    (hdouble : Tendsto (fun n => (((insert 0 (prefixMembers (S n) ⌊c * n⌋₊)) +
      (insert 0 (prefixMembers (S n) ⌊c * n⌋₊))).card : ℝ) / n) U (𝓝 (3 * P c))) :
    ∃ q : ℝ, Tendsto (fun n => (((prefixMembers (S n) ⌊c * n⌋₊) +
      (prefixMembers (S n) ⌊c * n⌋₊)).card : ℝ) / n) U (𝓝 q) ∧
      q < 3 * P c ∧ q ≤ 2 * P c + max (c - 2 * a) 0 := by
  let E (n : ℕ) := ⌊c * n⌋₊
  let C (n : ℕ) := prefixMembers (S n) (E n)
  let L (n : ℕ) := min (E n) (2 * leastPositive (S n) - 1)
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hc.le))
  have hxpos : ∀ᶠ n in U, 0 < leastPositive (S n) := by
    filter_upwards [(hP.tendsto c).eventually (lt_mem_nhds hm)] with n hn
    apply (Shared.leastPositive_le_of_semigroupPrefixCard_pos (E := E n) ?_).1
    by_contra! h
    have hz : semigroupPrefixCard (S n) ⌊c * n⌋₊ = 0 := Nat.eq_zero_of_le_zero h
    simp [prefixDensity, hz] at hn
  have hx : Tendsto (fun n => ((2 * leastPositive (S n) - 1 : ℕ) : ℝ) / n) U
      (𝓝 (2 * a)) := by
    have hone := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hP.le_atTop
    have h := (hP.scale.const_mul 2).sub hone
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hxpos] with n hn
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * leastPositive (S n)), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, sub_div, mul_div_assoc]
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 (min c (2 * a))) := by
    refine (hE.min hx).congr' (Eventually.of_forall fun n => ?_)
    dsimp only [L]
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
  have hcount (n : ℕ) :
      (((C n + C n).card : ℝ) / n) + (semigroupPrefixCard (S n) (L n) : ℝ) / n ≤
        ((insert 0 (C n) + insert 0 (C n)).card : ℝ) / n := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact_mod_cast positive_double_card (S n) (E n)
  obtain ⟨q, -, -, hq⟩ := Shared.boundedTendsto U (fun n => ((C n + C n).card : ℝ) / n)
      0 (3 * P c + 1) (by
    filter_upwards [hdouble.eventually (gt_mem_nhds (lt_add_one (3 * P c)))] with n hn
    have h : 0 ≤ (semigroupPrefixCard (S n) (L n) : ℝ) / n := by positivity
    exact ⟨by positivity, ((le_add_of_nonneg_right h).trans (hcount n)).trans hn.le⟩)
  have hcut := Shared.profileAlongCutoffs U S P hP.toIsProfile L _ hL
  have h := le_of_tendsto_of_tendsto' (hq.add hcut) hdouble hcount
  refine ⟨q, hq, by linarith, ?_⟩
  have hsub := Shared.profile_sub_le hP.toIsProfile (min_le_left c (2 * a))
  rcases le_total c (2 * a) with hle | hle
  · rw [min_eq_left hle] at h
    linarith [le_max_right (c - 2 * a) 0]
  · rw [min_eq_right hle] at hsub h
    linarith [le_max_left (c - 2 * a) 0]

end Erdos361.Reciprocal
