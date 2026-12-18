module

public import Erdos361.UpperBound.General.PhaseLimits
public import Erdos361.UpperBound.General.PhaseRoundingMoment
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Limiting phase rounding -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Erdos361

/-- The fractional part of the signed target divided by the period is the
normalized grid representative used in the finite rounding estimate. -/
private theorem fract_normalizedTargetPhase {n x E : ℕ} (hx : 0 < x) :
    Int.fract ((2 * (E : ℝ) - n) / (x : ℝ)) = (targetPhaseOffset n x E : ℝ) / (x : ℝ) := by
  let j : ℤ := 2 * (E : ℤ) - (n : ℤ)
  have hj : (j : ℝ) = 2 * (E : ℝ) - n := by
    dsimp only [j]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_two, Int.cast_natCast]
  rw [← hj, Int.fract_div_intCast_eq_div_intCast_mod,
    ← targetPhaseOffset_eq_emod (n := n) (E := E) hx, Int.cast_natCast]

/-- A sequence converging to a positive period consists eventually of positive periods. -/
private theorem eventually_pos_of_actualPeriod {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {y : ℕ → ℕ} {a : ℝ} (hy : IsActualPeriod l S y a) : ∀ᶠ n in l, 0 < y n := by
  filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn
  refine Nat.pos_of_ne_zero ?_
  intro h
  simp [h] at hn

/-- Pass the finite rounding estimate to the profile along any nontrivial filter on which the
exact reflected-pair budget eventually holds. -/
theorem phaseRounding_limit {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {y : ℕ → ℕ} {a s q : ℝ}
    (hP : IsProfile l S P) (hy : IsActualPeriod l S y a)
    (hmiss : ∀ᶠ n in l, n ∉ S n) (hs : 0 ≤ s)
    (hbudget : ∀ᶠ n : ℕ in l, 2 * ⌊s * (n : ℝ)⌋₊ + 1 ≤ n + y n)
    (hq : windowMass P a s / a ≤ q) (hq₁ : q ≤ 1 / 2) :
    P s ≤ (∫ t in 0..s, windowMass P a t / a) +
      a * phaseRounding q (Int.fract ((2 * s - 1) / a)) := by
  let ρ (t : ℝ) := windowMass P a t / a
  let Q (n : ℕ) := phaseDensity (S n) n (y n) s
  let E (n : ℕ) := ⌊s * n⌋₊
  let u (n : ℕ) := (2 * (E n : ℝ) - (n : ℝ)) / (y n : ℝ)
  let v := (2 * s - 1) / a
  have hn₀ := hP.le_atTop (eventually_gt_atTop 0)
  have hy₀ := eventually_pos_of_actualPeriod hy
  have hfinite : ∀ᶠ n in l, Q n ≤ 1 / 2 ∧ prefixDensity (S n) n s ≤
      (∫ t in 0..s, phaseDensity (S n) n (y n) t) +
        (y n : ℝ) / n * phaseRounding (Q n) (Int.fract (u n)) := by
    filter_upwards [hn₀, hy₀, hy.mem, hmiss, hbudget] with n hn hy₀' hy' hmiss' hbudget'
    have hf := phaseDensity_finite_rounding hn hy' hy₀' hs hmiss' hbudget'
    simp only [u, fract_normalizedTargetPhase (n := n) (E := E n) hy₀']
    exact ⟨hf.1, hf.2.1⟩
  have hQ : Tendsto Q l (𝓝 (ρ s)) := phaseDensity_tendsto hP hy hs
  have hQ₀ (n : ℕ) : 0 ≤ Q n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hρ : ρ s ∈ Icc 0 (1 / 2) :=
    ⟨ge_of_tendsto' hQ hQ₀, le_of_tendsto hQ (hfinite.mono fun _ h => h.1)⟩
  have hE : Tendsto (fun n => (E n : ℝ) / n) l (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hs))
  have hnum : Tendsto (fun n => 2 * ((E n : ℝ) / n) - 1) l (𝓝 (2 * s - 1)) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hE).sub tendsto_const_nhds
  have hu : Tendsto u l (𝓝 v) := by
    refine (hnum.div hy.tendsto hy.pos.ne').congr' ?_
    filter_upwards [hn₀] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (2 * ((E n : ℝ) / n) - 1) / ((y n : ℝ) / n) =
      (2 * (E n : ℝ) - (n : ℝ)) / (y n : ℝ)
    have hnorm : 2 * ((E n : ℝ) / n) - 1 = (2 * (E n : ℝ) - (n : ℝ)) / n := by
      field_simp [hn']
    rw [hnorm, div_div_div_cancel_right₀ hn']
  have hwithin : Tendsto (fun n => (Q n, u n)) l
      (𝓝[Icc 0 (1 / 2) ×ˢ (univ : Set ℝ)] (ρ s, v)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hQ.prodMk_nhds hu)
      (hfinite.mono fun n h => ⟨⟨hQ₀ n, h.1⟩, mem_univ _⟩)
  have hround := ((continuousOn_phaseRounding_fract (ρ s, v) ⟨hρ, mem_univ _⟩).tendsto).comp hwithin
  have hI := phaseDensity_integral_tendsto hP hy hs
  have hlim : P s ≤ (∫ t in 0..s, ρ t) + a * phaseRounding (ρ s) (Int.fract v) :=
    le_of_tendsto_of_tendsto (hP.tendsto s) (hI.add (hy.tendsto.mul hround))
      (hfinite.mono fun _ h => h.2)
  have hθ : Int.fract v ∈ Icc 0 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hmono := monotoneOn_phaseRounding hθ hρ ⟨hρ.1.trans hq, hq₁⟩ hq
  exact hlim.trans (by linarith only [mul_le_mul_of_nonneg_left hmono hy.pos.le])

/-- At cutoffs at most `1/2`, the finite budget follows from the floor bound and
the positive period. This is the profile form using the least positive member. -/
theorem standingProfile_phaseRounding {l : Filter ℕ} [l.NeBot]
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s q : ℝ}
    (hP : StandingProfile l S P a) (ha : 0 < a) (hs : 0 ≤ s) (hs₁ : s ≤ 1 / 2)
    (hq : windowMass P a s / a ≤ q) (hq₁ : q ≤ 1 / 2) :
    P s ≤ (∫ t in 0..s, windowMass P a t / a) +
      a * phaseRounding q (Int.fract ((2 * s - 1) / a)) := by
  have hy := leastPositive_actualPeriod hP ha
  apply phaseRounding_limit hP.toIsProfile hy hP.omits hs _ hq hq₁
  filter_upwards [eventually_pos_of_actualPeriod hy] with n hn
  have hfloor := Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg n))
  have hcut := mul_le_mul_of_nonneg_right hs₁ (Nat.cast_nonneg n)
  have hE : (2 : ℝ) * (⌊s * n⌋₊ : ℝ) ≤ n := by linarith only [hfloor, hcut]
  have hE' : 2 * ⌊s * n⌋₊ ≤ n := by exact_mod_cast hE
  omega

end Erdos361
