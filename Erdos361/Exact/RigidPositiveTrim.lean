module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Trimming the first occupied scales

If the minimum has positive scale, remove a prefix of zero limiting mass
so that doubling the new minimum reaches a prefix of positive mass.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Keep zero and the part of a submonoid strictly above a cutoff. -/
private def trim (S : AddSubmonoid ℕ) (E : ℕ) : AddSubmonoid ℕ where
  carrier := {x | x ∈ S ∧ (x = 0 ∨ E < x)}
  zero_mem' := ⟨S.zero_mem, Or.inl rfl⟩
  add_mem' {x y} hx hy := ⟨S.add_mem hx.1 hy.1, by
    have := hx.2
    have := hy.2
    omega⟩

/-- Removing a prefix costs at most the number of members in that prefix. -/
private theorem trim_counts (S : AddSubmonoid ℕ) (E V : ℕ) :
    semigroupPrefixCard S V ≤ semigroupPrefixCard (trim S E) V + semigroupPrefixCard S E ∧
      semigroupPrefixCard (trim S E) V ≤ semigroupPrefixCard S V := by
  classical
  unfold semigroupPrefixCard
  constructor
  · refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro x hx
    obtain ⟨hxV, hxS⟩ := Finset.mem_filter.mp hx
    rcases lt_or_ge E x with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxV, hxS, Or.inr h⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hxV).1, h⟩, hxS⟩)
  · refine Finset.card_le_card ?_
    intro x hx
    obtain ⟨hxV, hxS⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxV, hxS.1⟩

/-- A positive minimum scale allows trimming to the first range of positive
mass while preserving the entire profile and omission of the target. -/
theorem positive_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hc : 0 < c) (hm : 0 < P c) :
    ∃ (T : ℕ → AddSubmonoid ℕ) (b : ℝ), StandingProfile U T P b ∧ 0 < b ∧
      0 < P (min c (2 * b)) := by
  have hmono := Shared.profile_monotone hP.toIsProfile
  obtain ⟨t, ht, hzero, hdouble⟩ : ∃ t : ℝ, 0 < t ∧ P t = 0 ∧ 0 < P (2 * t) := by
    by_contra! h
    have hstep (i : ℕ) : P ((i + 1 : ℝ) * a) = 0 := by
      induction i with
      | zero =>
        simpa using Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
      | succ i ih =>
        apply le_antisymm _ (Shared.profile_nonneg hP.toIsProfile _)
        refine (hmono ?_).trans (h _ (by positivity) ih)
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
    obtain ⟨i, hi⟩ := exists_nat_gt (c / a)
    have hci : c ≤ (i + 1 : ℝ) * a := by linarith [(div_lt_iff₀ ha).mp hi]
    exact hm.not_ge ((hmono hci).trans_eq (hstep i))
  let T (n : ℕ) := trim (S n) ⌊t * n⌋₊
  have hT : IsProfile U T P := by
    refine ⟨hP.le_atTop, fun z => ?_⟩
    have hlim := (hP.tendsto z).sub (hP.tendsto t)
    rw [hzero, sub_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim (hP.tendsto z) ?_ ?_
    · intro n
      dsimp only [prefixDensity, T]
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      rw [sub_le_iff_le_add]
      exact_mod_cast (trim_counts (S n) ⌊t * n⌋₊ ⌊z * n⌋₊).1
    · intro n
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact_mod_cast (trim_counts (S n) ⌊t * n⌋₊ ⌊z * n⌋₊).2
  obtain ⟨b, htb, -, hb⟩ := Shared.boundedTendsto U
    (fun n => (leastPositive (T n) : ℝ) / n) t c (by
      filter_upwards [(hT.tendsto c).eventually (lt_mem_nhds hm),
        hT.le_atTop (eventually_gt_atTop 0)] with n hn hnpos
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      have hcard : 0 < semigroupPrefixCard (T n) ⌊c * n⌋₊ := by
        by_contra! h
        simp [prefixDensity, Nat.eq_zero_of_le_zero h] at hn
      obtain ⟨hx, hxE⟩ := Shared.leastPositive_le_of_semigroupPrefixCard_pos hcard
      have hmem : leastPositive (T n) ∈ T n :=
        (Nat.sInf_mem (show {x | 0 < x ∧ x ∈ T n}.Nonempty from by
          classical
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
          exact ⟨x, (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1,
            (Finset.mem_filter.mp hx).2⟩)).2
      have hfloor : ⌊t * n⌋₊ < leastPositive (T n) := hmem.2.resolve_left hx.ne'
      exact ⟨(le_div_iff₀ hnR).mpr ((Nat.floor_lt (by positivity)).mp hfloor).le,
        (div_le_iff₀ hnR).mpr ((Nat.cast_le.mpr hxE).trans (Nat.floor_le (by positivity)))⟩)
  refine ⟨T, b, ⟨hT, hP.omits.mono (fun _ hn hx => hn hx.1), hb⟩, ht.trans_le htb, ?_⟩
  rcases le_total c (2 * b) with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    exact hdouble.trans_le (hmono (by linarith))

end Erdos361.Reciprocal
