module

public import Erdos361.Exact.NinthsData
import all Erdos361.Exact.RigidPositiveTrim
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Moving the least scale to the start of positive mass -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

/-- Deleting positive members through the last zero of the profile
preserves the profile and makes every larger cutoff have positive mass. -/
theorem ninths_trim {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : NinthsData U S P a) :
    ∃ (T : ℕ → AddSubmonoid ℕ) (b : ℝ), NinthsData U T P b ∧
      (∀ t : ℝ, b < t → 0 < P t) ∧ a ≤ b := by
  have hP := D.hP
  have hm : 0 < P (4 / 9) := by rw [D.hm]; norm_num
  let Z := {t : ℝ | P t = 0}
  have haz : a ∈ Z := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hbound : BddAbove Z := by
    refine ⟨4 / 9, fun t ht => ?_⟩
    exact le_of_not_gt fun h => hm.not_ge ((profile_monotone hP.toIsProfile h.le).trans_eq ht)
  let b := sSup Z
  have hab : a ≤ b := le_csSup hbound haz
  have hb : 0 ≤ b := D.ha.trans hab
  have hz : P b = 0 := by
    refine le_antisymm ?_ (profile_nonneg hP.toIsProfile b)
    by_contra! h
    obtain ⟨t, ht, ht'⟩ := exists_lt_of_lt_csSup ⟨a, haz⟩
      (show b - P b / 2 < sSup Z by change b - P b / 2 < b; linarith)
    have hsub := profile_sub_le hP.toIsProfile (show t ≤ b from le_csSup hbound ht)
    change P t = 0 at ht
    linarith
  have hpos (t : ℝ) (ht : b < t) : 0 < P t :=
    lt_of_le_of_ne (profile_nonneg hP.toIsProfile t)
      (fun he => ht.not_ge (le_csSup hbound he.symm))
  let T (n : ℕ) := trim (S n) ⌊b * n⌋₊
  have hT : IsProfile U T P := by
    refine ⟨hP.le_atTop, fun z => ?_⟩
    have hlim := (hP.tendsto z).sub (hP.tendsto b)
    rw [hz, sub_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim (hP.tendsto z) ?_ ?_
    · intro n
      dsimp only [prefixDensity, T]
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      rw [sub_le_iff_le_add]
      exact_mod_cast (trim_counts (S n) ⌊b * n⌋₊ ⌊z * n⌋₊).1
    · intro n
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact_mod_cast (trim_counts (S n) ⌊b * n⌋₊ ⌊z * n⌋₊).2
  have hleast : ∀ᶠ n in U, 0 < leastPositive (T n) ∧
      b ≤ (leastPositive (T n) : ℝ) / n ∧ (leastPositive (T n) : ℝ) / n ≤ 4 / 9 := by
    filter_upwards [(hT.tendsto _).eventually (lt_mem_nhds hm),
      hT.le_atTop (eventually_gt_atTop 0)] with n hn hnpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hcard : 0 < semigroupPrefixCard (T n) ⌊(4 : ℝ) / 9 * n⌋₊ := by
      by_contra! h
      simp [prefixDensity, Nat.eq_zero_of_le_zero h] at hn
    obtain ⟨hx, hxE⟩ := leastPositive_le_of_semigroupPrefixCard_pos hcard
    have hmem : leastPositive (T n) ∈ T n := by
      classical
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
      obtain ⟨hxI, hxT⟩ := Finset.mem_filter.mp hx
      exact (Nat.sInf_mem (show {y | 0 < y ∧ y ∈ T n}.Nonempty from
        ⟨x, (Finset.mem_Icc.mp hxI).1, hxT⟩)).2
    have hfloor : ⌊b * n⌋₊ < leastPositive (T n) := hmem.2.resolve_left hx.ne'
    exact ⟨hx, (le_div_iff₀ hnR).mpr ((Nat.floor_lt (by positivity)).mp hfloor).le,
      (div_le_iff₀ hnR).mpr ((Nat.cast_le.mpr hxE).trans (Nat.floor_le (by positivity)))⟩
  obtain ⟨c, hc, _, hlim⟩ := boundedTendsto U (fun n => (leastPositive (T n) : ℝ) / n)
    b (4 / 9) (hleast.mono fun _ h => h.2)
  have he : c = b := le_antisymm (le_of_not_gt fun h =>
    (hpos c h).ne' (profileZeroBelowScale U T P c hT hlim c le_rfl)) hc
  subst c
  have hs : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (T n) :=
    (D.hS.and hleast).mono fun _ h => ⟨h.1.1, h.2.1⟩
  exact ⟨T, b, ⟨⟨hT, hP.omits.mono (fun _ hn hx => hn hx.1), hlim⟩, hs, hb, D.hm⟩, hpos, hab⟩

end Erdos361.Reciprocal
