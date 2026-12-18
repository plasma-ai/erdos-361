module

public import Erdos361.UpperBound.Rows.Row19.TopFee
public import Erdos361.UpperBound.General.PhaseLimits
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.TopRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The universal fourfold rounding fee -/

@[expose] public section

open Filter MeasureTheory Topology

namespace Erdos361.Row19

/-- A bounded order in the top projection gives the limiting fee `3a/22`. -/
theorem standingProfile_phaseFee_of_boundedTopRank {l : Filter ℕ} [l.NeBot]
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile l S P a) (ha : 0 < a) (hs : 0 ≤ s) (M : ℕ)
    (hTop : ∀ᶠ n in l, ∃ e : ℕ, 0 < e ∧ e ∣ leastPositive (S n) ∧ e ≤ M ∧
      11 * ((rowResidues (S n) (leastPositive (S n)) ⌊s * n⌋₊).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)).card ≤ 3 * e) :
    P s ≤ (∫ t in 0..s, windowMass P a t / a) + 3 * a / 22 := by
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod l S x a := leastPositive_actualPeriod hP ha
  have hI := phaseDensity_integral_tendsto hP.toIsProfile hx hs
  have hd := (tendsto_const_div_atTop_nhds_zero_nat ((M : ℝ) / 2)).mono_left hP.le_atTop
  have hlim := hI.add (((hx.tendsto.const_mul (3 : ℝ)).div_const 22).add hd)
  have hx₀ : ∀ᶠ n in l, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hpres := le_of_tendsto_of_tendsto (hP.tendsto s) hlim (by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hx.mem, hx₀, hTop] with n hn hS hn₀ ht
    obtain ⟨e, he, hex, heM, hrank⟩ := ht
    have hfin := phaseDensity_le_of_coarseTopRank hn hS hn₀ hs he hex hrank
    refine hfin.trans (add_le_add le_rfl ?_)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hcast : (e : ℝ) ≤ M := Nat.cast_le.mpr heM
    have hw : (3 * (x n : ℝ) / 22 + (e : ℝ) / 2) / n =
        3 * ((x n : ℝ) / n) / 22 + ((e : ℝ) / 2) / n := by ring
    rw [hw]
    exact add_le_add le_rfl
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcast (by norm_num)) hn'.le))
  simpa only [add_zero] using hpres

/-- A fourfold quotient of order at most `M` uses the coarse fee. Above `M` the ordinary
rounding moment uses the rank bound `1/4 + 1/(4M)`. -/
theorem phaseDensity_le_of_fourfoldBudget {S : AddSubmonoid ℕ} {n x M : ℕ} {s : ℝ}
    (hn : 0 < n) (hx : x ∈ S) (hx₀ : 0 < x) (hs : 0 ≤ s) (hmiss : n ∉ S)
    (h420 : 420 ∣ n) (hM : 0 < M) (hbudget : 4 * ⌊s * n⌋₊ + 1 ≤ n + x) :
    prefixDensity S n s ≤ (∫ t in 0..s, phaseDensity S n x t) +
      (x : ℝ) / n * (7 / 32 + 1 / (4 * M)) + (M : ℝ) / (2 * n) := by
  let E := ⌊s * n⌋₊
  let I := ∫ t in 0..s, phaseDensity S n x t
  obtain ⟨e, he, hex, _, hcap, hrank, hcount⟩ :=
    fourfoldWindowTopRank hx hx₀ hmiss h420 hbudget
  let B := (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod e)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx₀
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases hem : e ≤ M
  · refine (phaseDensity_le_of_coarseTopRank hn hx hx₀ hs he hex hrank).trans ?_
    have hcast : (e : ℝ) ≤ M := Nat.cast_le.mpr hem
    have hmain : 3 * (x : ℝ) / 22 ≤ (x : ℝ) * (7 / 32 + 1 / (4 * M)) := by
      have hsmall : (3 / 22 : ℝ) ≤ 7 / 32 + 1 / (4 * M) := by
        linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ 4 * (M : ℝ))]
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hx'.le]
    have htot := div_le_div_of_nonneg_right
      (add_le_add hmain (div_le_div_of_nonneg_right hcast (by norm_num : (0 : ℝ) ≤ 2))) hn'.le
    change I + (3 * (x : ℝ) / 22 + (e : ℝ) / 2) / n ≤ _
    have hw : ((x : ℝ) * (7 / 32 + 1 / (4 * M)) + (M : ℝ) / 2) / n =
        (x : ℝ) / n * (7 / 32 + 1 / (4 * M)) + (M : ℝ) / (2 * n) := by
      rw [add_div, div_div]
      ring
    rw [hw] at htot
    linarith only [htot]
  · let q := phaseDensity S n x s
    let θ := (targetPhaseOffset n x E : ℝ) / x
    have hq : q ≤ (B.card : ℝ) / e := by
      change ((rowResidues S x E).card : ℝ) / x ≤ _
      apply (div_le_iff₀ hx').mpr
      have hc : ((rowResidues S x E).card : ℝ) ≤ (B.card : ℝ) * ((x / e : ℕ) : ℝ) := by
        exact_mod_cast hcount
      have hdiv : ((x / e : ℕ) : ℝ) = (x : ℝ) / e :=
        (eq_div_iff he'.ne').mpr (by exact_mod_cast Nat.div_mul_cancel hex)
      rw [hdiv] at hc
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm (e : ℝ)⁻¹ (x : ℝ)] using hc
    have hB₄ : 4 * B.card ≤ e + 1 := by
      change B.card ≤ fourfoldTopRankCap e at hcap
      unfold fourfoldTopRankCap at hcap
      omega
    have hb : (B.card : ℝ) / e ≤ 1 / 4 + 1 / (4 * e) := by
      apply (div_le_iff₀ he').mpr
      have hcalc : (1 / 4 + 1 / (4 * (e : ℝ))) * e = (e + 1) / 4 := by
        field_simp [he'.ne']
      have hreal : 4 * (B.card : ℝ) ≤ (e : ℝ) + 1 := by exact_mod_cast hB₄
      rw [hcalc]
      linarith only [hreal]
    have hrecip : (1 : ℝ) / (4 * e) ≤ 1 / (4 * M) :=
      div_le_div_of_nonneg_left one_pos.le (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_left 4 (le_of_lt (lt_of_not_ge hem)))
    have hqcap : q ≤ 1 / 4 + 1 / (4 * M) := hq.trans (hb.trans (add_le_add le_rfl hrecip))
    have hθ : 0 ≤ θ := by dsimp [θ]; positivity
    have hfactor : 0 ≤ θ / 2 * max 0 (q - θ / 2) :=
      mul_nonneg (by positivity) (le_max_left _ _)
    have hf : phaseRounding q θ ≤ 7 / 32 + 1 / (4 * M) := by
      unfold phaseRounding
      nlinarith only [hfactor, hqcap, sq_nonneg (q - 1 / 4),
        div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ 4 * (M : ℝ))]
    have hfinite := phaseDensity_finite_rounding hn hx hx₀ hs hmiss (by omega)
    have hbound : prefixDensity S n s ≤ I + (x : ℝ) / n * phaseRounding q θ := hfinite.2.1
    exact hbound.trans (by
      have hm := mul_le_mul_of_nonneg_left hf (div_nonneg hx'.le hn'.le)
      linarith only [hm, div_nonneg hM'.le (by positivity : 0 ≤ 2 * (n : ℝ))])

/-- On multiples of `420`, the fourfold budget bounds the limiting phase fee by
`7a/32`, uniformly over bounded and unbounded top quotient orders. -/
theorem standingProfile_fourfoldPhaseFee {l : Filter ℕ} [l.NeBot]
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile l S P a) (ha : 0 < a) (hs : 0 ≤ s)
    (h420 : ∀ᶠ n in l, 420 ∣ n) (hbudget : 4 * s < 1 + a) :
    P s ≤ (∫ t in 0..s, windowMass P a t / a) + 7 * a / 32 := by
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod l S x a := leastPositive_actualPeriod hP ha
  have hI := phaseDensity_integral_tendsto hP.toIsProfile hx hs
  by_contra! h
  let ε := (P s - (∫ t in 0..s, windowMass P a t / a) - 7 * a / 32) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (a / (4 * ε))
  have hM' : (0 : ℝ) < M := (div_pos ha (by positivity)).trans hM
  have hM₀ : 0 < M := Nat.cast_pos.mp hM'
  have herror : a * (1 / (4 * (M : ℝ))) < ε := by
    have h := (div_lt_iff₀ (show 0 < 4 * ε by positivity)).mp hM
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith only [h]
  have hb : ∀ᶠ n in l, 4 * s - 1 < (x n : ℝ) / n :=
    hx.tendsto.eventually (lt_mem_nhds (show 4 * s - 1 < a by linarith))
  have hx₀ : ∀ᶠ n in l, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hlim := (hI.add (hx.tendsto.mul (tendsto_const_nhds (x := (7 / 32 + 1 / (4 * M) : ℝ))))).add
    ((tendsto_const_div_atTop_nhds_zero_nat ((M : ℝ) / 2)).mono_left hP.le_atTop)
  have hpres := le_of_tendsto_of_tendsto (hP.tendsto s) hlim (by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hx.mem, hx₀, hP.omits, h420, hb]
      with n hn hxS hn₀ hmiss hdiv hb'
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstrict := (lt_div_iff₀ hn').mp hb'
    have hfloor := Nat.floor_le (show 0 ≤ s * n by positivity)
    have hbudget' : 4 * ⌊s * n⌋₊ < n + x n := by
      exact_mod_cast (show 4 * (⌊s * n⌋₊ : ℝ) < n + x n by linarith only [hstrict, hfloor])
    simpa only [div_div] using
      phaseDensity_le_of_fourfoldBudget hn hxS hn₀ hs hmiss hdiv hM₀ (by omega))
  dsimp [ε] at hε herror
  nlinarith only [hpres, herror, hε]

end Erdos361.Row19
