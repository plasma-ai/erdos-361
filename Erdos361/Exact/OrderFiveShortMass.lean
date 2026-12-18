module

public import Erdos361.UpperBound.Rows.Row10.ShortGates
import Erdos361.UpperBound.Rows.T1.Anchor
import Erdos361.UpperBound.Rows.T1.ClippedBlock
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Short-prefix mass at equality in the order-five bound -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row10

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}

/-- A deficit in the short prefix would make the high part exceed its cap. -/
theorem order_five_short_mass (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 3 / 8 < c) (hu : c ≤ 9 / 22) (heq : P c = (2 * c - 1 / 4) / 5) :
    shortMass c ≤ P (shortCutoff c) := by
  classical
  by_contra! hbad
  unfold shortMass at hbad
  let A := shortCutoff c
  let E (n : ℕ) := ⌊c * n⌋₊
  let T (n : ℕ) := ⌊A * n⌋₊
  let m := P c - P A
  have hA : 0 < A := lt_min (by norm_num) (by linarith)
  have hAc : A ≤ c := (min_le_left _ _).trans (by linarith)
  have hcap : shortHighCap c < m := by unfold m A; linarith
  have hm : 1 / 12 < m := (le_max_left _ _).trans_lt hcap
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 A) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le hA.le))
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (hA.le.trans hAc)))
  have hTE : ∀ᶠ n in U, T n ≤ E n := Eventually.of_forall fun n =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right hAc (Nat.cast_nonneg n))
  obtain ⟨lo, hi, a', b, hblock⟩ :=
    T1.exists_clippedBlock hP.toIsProfile hTE hT hE (by linarith : 0 < m)
  have hb : 1 / 3 < b := by
    by_contra! hb
    exact hm.not_ge (hblock.mass_le_profile.trans
      ((Shared.profile_monotone hP.toIsProfile hb).trans (T1.profile_le_third hP hS)))
  apply hcap.not_ge
  apply shortHigh_mass_le hP.le_atTop hP.omits (hS.mono fun _ h => h.1) hu hblock.members
    hblock.leastScale hblock.greatestScale hblock.mass hblock.lower hb hblock.upper
  rcases lt_or_ge (c / 4) m with h | h
  · exact Or.inr h
  left
  have hp : 0 < P A := by unfold m at h; linarith
  filter_upwards [(hP.tendsto A).eventually (lt_mem_nhds hp)] with n hn
  have hcard : 0 < semigroupPrefixCard (S n) (T n) := by
    by_contra! hz
    have he : semigroupPrefixCard (S n) (T n) = 0 := by omega
    simp [prefixDensity, ← show T n = ⌊A * n⌋₊ from rfl, he] at hn
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  obtain ⟨hI, hxS⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx0, hxT⟩ := Finset.mem_Icc.mp hI
  exact ⟨x, hx0, hxS, (Nat.cast_le.mpr hxT).trans
    (Nat.floor_le (mul_nonneg hA.le (Nat.cast_nonneg n)))⟩

theorem order_five_nine_pos (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (heq : P (9 / 22) = (2 * (9 / 22) - 1 / 4) / 5) :
    0 < P (1 / 11) := by
  have h := order_five_short_mass hP hS (by norm_num) le_rfl heq
  rw [show shortCutoff (9 / 22) = 1 / 11 by norm_num [shortCutoff]] at h
  exact (shortMass_pos_and_cutoff_le (by norm_num) le_rfl).1.trans_le h

end Erdos361.Reciprocal
