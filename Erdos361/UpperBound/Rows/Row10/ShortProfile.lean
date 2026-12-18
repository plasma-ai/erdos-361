module

public import Erdos361.UpperBound.Rows.Row10.ShortHigh
import Erdos361.UpperBound.Rows.T1.Anchor
import Erdos361.UpperBound.Rows.T1.ClippedBlock
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Extract the short-prefix excess from a row 10 profile -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row10

/-- A profile exceeding the row benchmark in the short-prefix range must have enough mass
below the dividing cutoff to apply the conductor rule. -/
theorem shortPrefix_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hcl : 53 / 144 ≤ c) (hch : c ≤ 9 / 22) (hex : (2 * c - 1 / 4) / 5 < P c) :
    (2 * c - 1 / 4) / 5 - shortHighCap c < P (shortCutoff c) := by
  classical
  by_contra! hbad
  let A := shortCutoff c
  let E (n : ℕ) := ⌊c * n⌋₊
  let T (n : ℕ) := ⌊A * n⌋₊
  let m := P c - P A
  have hA0 : 0 < A := lt_min (by norm_num) (by linarith)
  have hAc : A ≤ c := (min_le_left _ _).trans (by linarith)
  have hmH : shortHighCap c < m := by dsimp [m, A]; linarith
  have hm0 : 0 < m := (show (0 : ℝ) < 1 / 12 by norm_num).trans_le
    ((le_max_left _ _).trans hmH.le)
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 A) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hA0.le))
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (hA0.le.trans hAc)))
  have hTE : ∀ᶠ n in U, T n ≤ E n := Eventually.of_forall fun n =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right hAc (Nat.cast_nonneg n))
  obtain ⟨lo, hi, a', b, hblock⟩ := T1.exists_clippedBlock hP.toIsProfile hTE hT hE hm0
  have hbmass : m ≤ P b := hblock.mass_le_profile
  have hb : 1 / 3 < b := by
    by_contra! hb
    have := (Shared.profile_monotone hP.toIsProfile hb).trans (T1.profile_le_third hP hS)
    have hH : (1 : ℝ) / 12 ≤ shortHighCap c := le_max_left _ _
    linarith
  have hsmall : (∀ᶠ n in U, ∃ x : ℕ, 0 < x ∧ x ∈ S n ∧ (x : ℝ) ≤ A * n) ∨ c / 4 < m := by
    by_cases hv : ∀ᶠ n in U, ∃ x : ℕ, 0 < x ∧ x ∈ S n ∧ (x : ℝ) ≤ A * n
    · exact Or.inl hv
    · right
      have hzero : ∀ᶠ n in U, prefixDensity (S n) n A = 0 := by
        filter_upwards [Ultrafilter.eventually_not.mpr hv] with n hn
        have hcard : semigroupPrefixCard (S n) (T n) = 0 := by
          apply Nat.eq_zero_of_not_pos
          intro hpos
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
          obtain ⟨hx', hxS⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx0, hxE⟩ := Finset.mem_Icc.mp hx'
          exact hn ⟨x, by omega, hxS, (Nat.cast_le.mpr hxE).trans
            (Nat.floor_le (by positivity : 0 ≤ A * n))⟩
        simp [prefixDensity, ← show T n = ⌊A * n⌋₊ from rfl, hcard]
      have hPA : P A = 0 := tendsto_nhds_unique (hP.tendsto A)
        (tendsto_const_nhds.congr' (hzero.mono fun _ hn => hn.symm))
      dsimp [m]
      rw [hPA]
      linarith
  exact hmH.not_ge (shortHigh_mass_le hP.le_atTop hP.omits (hS.mono fun _ hn => hn.1)
    hch hblock.members hblock.leastScale hblock.greatestScale hblock.mass hblock.lower hb hblock.upper hsmall)

end Erdos361.Row10
