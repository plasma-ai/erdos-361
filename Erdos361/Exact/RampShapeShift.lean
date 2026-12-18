module

public import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.MiddleTwelve
import Mathlib.Tactic.Linarith

/-!
# Propagating equality along the first prime ramp

When the least positive element has scale zero, multiples of it
approximate any prescribed rightward shift. Translation therefore
forces the limiting profile to have nondecreasing increments.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem shift_count {S : AddSubmonoid ℕ} {z L R : ℕ} (hz : z ∈ S) (h : L ≤ R) :
    semigroupPrefixCard S R + semigroupPrefixCard S (L + z) ≤
      semigroupPrefixCard S L + semigroupPrefixCard S (R + z) := by
  classical
  have hcard : ((Finset.Ioc L R).filter (· ∈ S)).card ≤
      ((Finset.Ioc (L + z) (R + z)).filter (· ∈ S)).card := by
    refine Finset.card_le_card_of_injOn (· + z) ?_ (fun _ _ _ _ he => Nat.add_right_cancel he)
    intro x hx
    obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.add_lt_add_right hl z, Nat.add_le_add_right hr z⟩, S.add_mem hs hz⟩
  rw [Shared.semigroupPrefixCard_eq_add S h,
    Shared.semigroupPrefixCard_eq_add S (Nat.add_le_add_right h z)]
  omega

/-- At scale zero the profile gains at least as much in a translated interval. -/
theorem ramp_shift {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {x y z : ℝ}
    (hP : StandingProfile U S P 0) (hx : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n))
    (hlo : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    P y + P (x + z) ≤ P x + P (y + z) := by
  let X (n : ℕ) := leastPositive (S n)
  let D (n : ℕ) := ⌊z * n⌋₊ / X n * X n
  let F (a : ℝ) (n : ℕ) := ⌊a * n⌋₊
  have hf (a : ℝ) (ha : 0 ≤ a) : Tendsto (fun n : ℕ => (F a n : ℝ) / n) U (𝓝 a) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le ha))
  have hd : Tendsto (fun n : ℕ => (D n : ℝ) / n) U (𝓝 z) := by
    have hlow := (hf z hz).sub hP.scale
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (hf z hz) ?_ ?_
    · filter_upwards [hx] with n hn
      rw [sub_le_iff_le_add, ← add_div, ← Nat.cast_add]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      apply Nat.cast_le.mpr
      have ht := Nat.lt_mul_div_succ (F z n) hn
      rw [Nat.mul_succ, Nat.mul_comm] at ht
      exact ht.le
    · exact Eventually.of_forall fun n =>
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)) (Nat.cast_nonneg n)
  have hshift (a : ℝ) (ha : 0 ≤ a) :
      Tendsto (fun n : ℕ => (semigroupPrefixCard (S n) (F a n + D n) : ℝ) / n)
        U (𝓝 (P (a + z))) := by
    apply Shared.profileAlongCutoffs U S P hP.toIsProfile
    simpa only [Nat.cast_add, add_div] using (hf a ha).add hd
  apply le_of_tendsto_of_tendsto ((hP.tendsto y).add (hshift x hlo))
    ((hP.tendsto x).add (hshift y (hlo.trans hxy)))
  filter_upwards [hx] with n hn
  have hxS : X n ∈ S n := by
    rcases Set.eq_empty_or_nonempty {x | 0 < x ∧ x ∈ S n} with h | h
    · simp [leastPositive, h] at hn
    · exact (Nat.sInf_mem h).2
  have hdS : D n ∈ S n := by
    simpa only [smul_eq_mul] using (S n).nsmul_mem hxS (⌊z * n⌋₊ / X n)
  have hle : F x n ≤ F y n :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg n))
  simp only [prefixDensity, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (shift_count hdS hle)) (Nat.cast_nonneg n)

/-- A profile meeting the affine upper bound at an interior point must
meet it at one third. -/
theorem ramp_third_mass {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {c : ℝ} (hP : StandingProfile U S P 0)
    (hx : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n))
    (hdiv : ∀ᶠ n in (U : Filter ℕ), 12 ∣ n)
    (hc : 1 / 4 < c) (hc' : c < 1 / 3) (hm : (2 * c - 1 / 4) / 5 ≤ P c) :
    1 / 12 ≤ P (1 / 3) := by
  have hstep {x z : ℝ} (hl : 1 / 4 ≤ x - z) (hu : x ≤ 1 / 3) (hz : 0 ≤ z)
      (hm : (2 * x - 1 / 4) / 5 ≤ P x) : (2 * (x + z) - 1 / 4) / 5 ≤ P (x + z) := by
    have hupper := Shared.profileLeOfThreshold U S P 12 (x - z) _
      hP.toIsProfile (by linarith) (hdiv.and hP.omits)
      (middleThreshold_twelve_affine hl (by linarith))
    have h := ramp_shift (x := x - z) (y := x) hP hx (by linarith) (by linarith) hz
    rw [sub_add_cancel] at h
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 / 3 - c) / (c - 1 / 4))
  have hb : 1 / 3 - c ≤ (k : ℝ) * (c - 1 / 4) :=
    ((div_lt_iff₀ (sub_pos.mpr hc)).mp hk).le
  clear hk
  induction k generalizing c with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hb
    linarith
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hb
    by_cases h : 1 / 3 ≤ c + (c - 1 / 4)
    · have hlast := hstep (z := 1 / 3 - c) (by linarith) hc'.le (by linarith) hm
      rw [add_sub_cancel] at hlast
      linarith
    · have hnext := hstep (z := c - 1 / 4) (by linarith) hc'.le (by linarith) hm
      exact ih (by linarith) (lt_of_not_ge h) hnext
        (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_pos.mpr hc).le])

end Erdos361.Reciprocal
