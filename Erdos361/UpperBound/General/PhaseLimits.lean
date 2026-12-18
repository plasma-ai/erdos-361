module

public import Erdos361.UpperBound.General.PhaseIntegral
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform convergence and integration of phase densities -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Erdos361

/-- A common Lipschitz bound up to vanishing errors promotes pointwise convergence
on a compact set to uniform convergence, along any nontrivial filter. -/
private theorem tendstoUniformlyOn_of_approxLipschitz {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {err : ι → ℝ} {K : Set ℝ} {L : ℝ}
    (hK : IsCompact K) (hL : 0 ≤ L) (herr : Tendsto err l (𝓝 0))
    (hpoint : ∀ z ∈ K, Tendsto (fun i => F i z) l (𝓝 (f z)))
    (happrox : ∀ᶠ i in l, ∀ z ∈ K, ∀ w ∈ K,
      dist (F i z) (F i w) ≤ L * dist z w + err i) :
    TendstoUniformlyOn F f l K := by
  have hlim (z : ℝ) (hz : z ∈ K) (w : ℝ) (hw : w ∈ K) :
      dist (f z) (f w) ≤ L * dist z w := by
    have hr : Tendsto (fun i => L * dist z w + err i) l (𝓝 (L * dist z w)) := by
      simpa only [add_zero] using tendsto_const_nhds.add herr
    exact le_of_tendsto_of_tendsto ((hpoint z hz).dist (hpoint w hw)) hr
      (happrox.mono fun i hi => hi z hz w hw)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ := ε / (4 * (L + 1))
  have hfour : 0 < ε / 4 := by positivity
  have hL' : 0 < L + 1 := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hprod : (L + 1) * δ = ε / 4 := by
    dsimp [δ]
    field_simp [hL'.ne']
  have hLδ : L * δ ≤ ε / 4 := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
  obtain ⟨C, hCK, hCf, hcover⟩ := hK.finite_cover_balls hδ
  have hC : ∀ᶠ i in l, ∀ z ∈ hCf.toFinset, dist (f z) (F i z) < ε / 4 := by
    apply (eventually_all_finset _).mpr
    intro z hz
    have ht := (Metric.tendsto_nhds.mp (hpoint z (hCK (hCf.mem_toFinset.mp hz)))) _ hfour
    exact ht.mono fun i hi => by simpa only [dist_comm (f z) (F i z)] using hi
  filter_upwards [hC, happrox, herr.eventually (Iio_mem_nhds hfour)] with i hCi hai hei z hz
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hcover hz)
  have hwK := hCK hw
  have hdist : L * dist z w ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hzw).le hL).trans hLδ
  have hdist' : L * dist w z ≤ ε / 4 := by rwa [dist_comm w z]
  exact (dist_triangle4 (f z) (f w) (F i w) (F i z)).trans_lt
    (by linarith only [hlim z hz w hwK, hCi w (hCf.mem_toFinset.mpr hw), hai w hwK z hz,
      hdist, hdist', hei])

/-- A monotone function's ordered difference bound is a bound on distances. -/
private theorem dist_le_of_ordered_diff {f : ℝ → ℝ} {K : Set ℝ} {L ε : ℝ}
    (hf : Monotone f)
    (h : ∀ z ∈ K, ∀ w ∈ K, z ≤ w → f w - f z ≤ L * (w - z) + ε) :
    ∀ z ∈ K, ∀ w ∈ K, dist (f z) (f w) ≤ L * dist z w + ε := by
  have hordered (z : ℝ) (hz : z ∈ K) (w : ℝ) (hw : w ∈ K) (hzw : z ≤ w) :
      dist (f w) (f z) ≤ L * dist w z + ε := by
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf hzw)),
      abs_of_nonneg (sub_nonneg.mpr hzw)] using h z hz w hw hzw
  intro z hz w hw
  rcases le_total z w with hzw | hwz
  · rw [dist_comm (f z) (f w), dist_comm z w]
    exact hordered z hz w hw hzw
  · exact hordered w hw z hz hwz

/-- Prefix densities of a profile converge uniformly on each compact set of cutoffs. -/
theorem prefixDensity_tendstoUniformlyOn {l : Filter ℕ} [l.NeBot]
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} (hP : IsProfile l S P) {K : Set ℝ}
    (hK : IsCompact K) : TendstoUniformlyOn (fun n => prefixDensity (S n) n) P l K := by
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / n) l (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
  refine tendstoUniformlyOn_of_approxLipschitz hK zero_le_one hzero (fun z _ => hP.tendsto z) ?_
  refine Eventually.of_forall fun n => dist_le_of_ordered_diff
    (fun _ _ h => Shared.prefixDensity_mono (S n) n h) ?_
  intro z _ w _ hzw
  simpa only [one_mul] using Shared.prefixDensity_sub_le (S n) n hzw

/-- At a fixed nonnegative cutoff the projected density converges to the window mass
divided by the limiting period. -/
theorem phaseDensity_tendsto {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a t : ℝ} (hP : IsProfile l S P) (hy : IsActualPeriod l S y a)
    (ht : 0 ≤ t) :
    Tendsto (fun n => phaseDensity (S n) n (y n) t) l (𝓝 (windowMass P a t / a)) := by
  have hfloor : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) l (𝓝 t) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le ht))
  have hraw := Shared.projectedPrefixLimit l S P y a hP hy _ t hfloor
  apply (hraw.div hy.tendsto hy.pos.ne').congr'
  filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
  change ((rowResidues (S n) (y n) ⌊t * n⌋₊).card : ℝ) / n / ((y n : ℝ) / n) =
    phaseDensity (S n) n (y n) t
  by_cases h : y n = 0
  · simp [phaseDensity, h]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hy' : (y n : ℝ) ≠ 0 := by exact_mod_cast h
    unfold phaseDensity
    field_simp [hn', hy']

/-- Phase densities converge uniformly on each compact interval of nonnegative cutoffs.
The exact last-window count gives the required approximate Lipschitz bound. -/
theorem phaseDensity_tendstoUniformlyOn {l : Filter ℕ} [l.NeBot]
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {y : ℕ → ℕ} {a s : ℝ}
    (hP : IsProfile l S P) (hy : IsActualPeriod l S y a) :
    TendstoUniformlyOn (fun n => phaseDensity (S n) n (y n))
      (fun t => windowMass P a t / a) l (Icc 0 s) := by
  let L := (a / 2)⁻¹
  have ha : 0 < a / 2 := by linarith [hy.pos]
  have hL : 0 ≤ L := inv_nonneg.mpr ha.le
  have hzero : Tendsto (fun n : ℕ => L * (1 / (n : ℝ))) l (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop)
  refine tendstoUniformlyOn_of_approxLipschitz isCompact_Icc hL hzero
    (fun z hz => phaseDensity_tendsto hP hy hz.1) ?_
  have hscale : ∀ᶠ n in l, a / 2 < (y n : ℝ) / n :=
    hy.tendsto.eventually (lt_mem_nhds (by linarith [hy.pos]))
  filter_upwards [hy.mem, hscale, hP.le_atTop (eventually_gt_atTop 0)] with n hnS hna hn
  let b := (y n : ℝ) / n
  have hb : 0 < b := ha.trans hna
  have hy₀ : 0 < y n := by
    refine Nat.pos_of_ne_zero ?_
    intro h
    simp [b, h] at hb
  refine dist_le_of_ordered_diff (phaseDensity_monotone (S n) n (y n)) ?_
  intro z hz w hw hzw
  have hsteple : (if w < b then (1 : ℝ) else 0) ≤ if z < b then 1 else 0 := by
    by_cases hw' : w < b
    · simp [hw', hzw.trans_lt hw']
    · simp only [ite_eq_right hw']
      split_ifs <;> norm_num
  have hwEq := phaseDensity_eq_window hn hnS hy₀ hw.1
  have hzEq := phaseDensity_eq_window hn hnS hy₀ hz.1
  change phaseDensity (S n) n (y n) w =
    (prefixDensity (S n) n w - prefixDensity (S n) n (w - b)) / b +
      (if w < b then 1 else 0) / (y n : ℝ) at hwEq
  change phaseDensity (S n) n (y n) z =
    (prefixDensity (S n) n z - prefixDensity (S n) n (z - b)) / b +
      (if z < b then 1 else 0) / (y n : ℝ) at hzEq
  have hprefix := Shared.prefixDensity_sub_le (S n) n hzw
  have hshift := Shared.prefixDensity_mono (S n) n (sub_le_sub_right hzw b)
  have hnum : 0 ≤ w - z + 1 / (n : ℝ) := add_nonneg (sub_nonneg.mpr hzw) (by positivity)
  calc
    _ ≤ (w - z + 1 / (n : ℝ)) / b := by
      rw [hwEq, hzEq]
      have hpart := div_le_div_of_nonneg_right
        (show prefixDensity (S n) n w - prefixDensity (S n) n (w - b) -
            (prefixDensity (S n) n z - prefixDensity (S n) n (z - b)) ≤
            w - z + 1 / (n : ℝ) by linarith only [hprefix, hshift]) hb.le
      rw [sub_div] at hpart
      linarith only [hpart, div_le_div_of_nonneg_right hsteple (Nat.cast_nonneg (y n))]
    _ ≤ (w - z + 1 / (n : ℝ)) / (a / 2) := div_le_div_of_nonneg_left hnum ha hna.le
    _ = L * (w - z) + L * (1 / (n : ℝ)) := by rw [div_eq_inv_mul, mul_add]

/-- The limiting phase integral along a profile, for every nonnegative cutoff. -/
theorem phaseDensity_integral_tendsto {l : Filter ℕ} [l.NeBot]
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {y : ℕ → ℕ} {a s : ℝ}
    (hP : IsProfile l S P) (hy : IsActualPeriod l S y a) (hs : 0 ≤ s) :
    Tendsto (fun n => ∫ t in 0..s, phaseDensity (S n) n (y n) t) l
      (𝓝 (∫ t in 0..s, windowMass P a t / a)) := by
  let ρ (t : ℝ) := windowMass P a t / a
  let F (n : ℕ) := phaseDensity (S n) n (y n)
  have hρ : Monotone ρ := by
    intro z w hzw
    exact div_le_div_of_nonneg_right ((Shared.windowMassBounds l S P y a hP hy).1 hzw) hy.pos.le
  have h := phaseDensity_tendstoUniformlyOn (s := s) hP hy
  have hzero : TendstoUniformlyOn (fun n t => F n t - ρ t) 0 l (uIcc 0 s) := by
    rw [uIcc_of_le hs]
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn t ht
    have h' : dist (ρ t) (F n t) < ε := hn t ht
    simpa only [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_sub_comm] using h'
  have hint := hzero.tendsto_intervalIntegral_nhds_zero (μ := volume)
  have hdiff : ∀ n : ℕ, (∫ t in 0..s, F n t - ρ t) =
      (∫ t in 0..s, F n t) - ∫ t in 0..s, ρ t :=
    fun n => intervalIntegral.integral_sub (phaseDensity_monotone (S n) n (y n)).intervalIntegrable
      hρ.intervalIntegrable
  have hh := (hint.congr hdiff).add_const (∫ t in 0..s, ρ t)
  simpa only [sub_add_cancel, zero_add] using hh

end Erdos361
