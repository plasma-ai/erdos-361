module

public import Erdos361.UpperBound.Shared.Statements
public import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Anchors.A2.Elementary
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T7.DonorPurity
import Erdos361.UpperBound.Rows.T7.TwoFibers
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large-scale donor in Row 4

At least scales in `[2/15, 29/215]`, the prefix through `23/60 - a` cannot
have the required mass. A sixfold Lev block excludes all types with parameter
one. For the other two types, doubling the donor gives a lower bound in the
same interval where a triple at the donor's maximum gives an upper bound.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row4

open Shared

/-- The doubled donor carries Freiman's lower bound between twice its endpoints. -/
theorem donorDouble {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t b : ℝ} {d : ℕ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (ht : 0 ≤ t) (hp : 0 < P t) (hd : 1 ≤ d)
    (hbLim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hwLim : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hext : ∀ᶠ n in U, leastPositive (S n) ∈ prefixMembers (S n) ⌊t * n⌋₊ ∧
      y n ∈ prefixMembers (S n) ⌊t * n⌋₊ ∧
      prefixMembers (S n) ⌊t * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hstep : ∀ᶠ n in U, differenceStep (prefixMembers (S n) ⌊t * n⌋₊) (leastPositive (S n)) = d) :
    min (3 * P t) (P t + (b - a) / d) ≤ P (2 * b) - P (2 * a) := by
  classical
  have hl := hP.le_atTop
  let X (n : ℕ) := prefixMembers (S n) ⌊t * n⌋₊
  let lo (n : ℕ) := leastPositive (S n)
  -- The lower end `2 x_n - 1` of the double has scale `2 a`.
  have hlo2 : Tendsto (fun n => ((2 * leastPositive (S n) - 1 : ℕ) : ℝ) / n) U (𝓝 (2 * a)) := by
    have h := (hP.scale.const_mul 2).sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hext] with n hn
    have hx : 0 < leastPositive (S n) := (mem_prefixMembers.mp hn.1).1.1
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    push_cast
    ring
  have hy2 : Tendsto (fun n => ((2 * y n : ℕ) : ℝ) / n) U (𝓝 (2 * b)) :=
    (hbLim.const_mul 2).congr fun n => by push_cast; ring
  -- The double has a limiting scale `c ≤ P(2 b) - P(2 a)`.
  obtain ⟨c, -, -, hc⟩ := boundedTendsto U (fun n => ((X n + X n).card : ℝ) / n) 0 (2 * t + 1)
    (by
      filter_upwards [hl (eventually_gt_atTop 0)] with n hn
      have hsub : X n + X n ⊆ Finset.range (2 * ⌊t * n⌋₊ + 1) := fun z hz => by
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
        have := (mem_prefixMembers.mp hu).1.2
        have := (mem_prefixMembers.mp hv).1.2
        exact Finset.mem_range.mpr (by omega)
      have hcard : ((X n + X n).card : ℝ) ≤ 2 * ⌊t * n⌋₊ + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hfl : (⌊t * n⌋₊ : ℝ) ≤ t * n := Nat.floor_le (by positivity)
      refine ⟨by positivity, (div_le_iff₀ (by linarith)).mpr ?_⟩
      nlinarith)
  have hcP : c ≤ P (2 * b) - P (2 * a) := by
    refine le_of_tendsto_of_tendsto hc ((profileAlongCutoffs U S P hP.toIsProfile _ _ hy2).sub
      (profileAlongCutoffs U S P hP.toIsProfile _ _ hlo2)) ?_
    filter_upwards [hext, hl (eventually_gt_atTop 0)] with n hn hn0
    have hlx : lo n = leastPositive (S n) := rfl
    have hx : 0 < lo n := (mem_prefixMembers.mp hn.1).1.1
    have hxy : lo n ≤ y n := (Finset.mem_Icc.mp (hn.2.2 hn.2.1)).1
    have hsub : X n + X n ⊆ (Finset.Ioc (2 * lo n - 1) (2 * y n)).filter (· ∈ S n) :=
      fun z hz => by
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
        have hu' := Finset.mem_Icc.mp (hn.2.2 hu)
        have hv' := Finset.mem_Icc.mp (hn.2.2 hv)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
          (S n).add_mem (mem_prefixMembers.mp hu).2 (mem_prefixMembers.mp hv).2⟩
    have hle : (X n + X n).card + semigroupPrefixCard (S n) (2 * lo n - 1) ≤
        semigroupPrefixCard (S n) (2 * y n) := by
      have := Finset.card_le_card hsub
      rw [semigroupPrefixCard_eq_add (S n) (show 2 * lo n - 1 ≤ 2 * y n by omega)]
      omega
    have hleR : ((X n + X n).card : ℝ) + semigroupPrefixCard (S n) (2 * lo n - 1) ≤
        semigroupPrefixCard (S n) (2 * y n) := by exact_mod_cast hle
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hfr := limitingFreiman U X d (P t) (b - a) c lo y (by
      filter_upwards [hext, hstep] with n hn hn'
      exact ⟨hn.1, hn.2.1, hn.2.2, hn'⟩) hd hl (hP.tendsto t) hp hwLim hc
  exact hfr.trans hcP

/-- The upper end of the large scales on multiples of `4620`. -/
theorem largeDonor : ScaledPrefixBound 4620 (23 / 60) (1 / 12) (2 / 15) (29 / 215) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hc _ ha ha' hH => ?_
  have h4620 := hc.mono fun _ hn => hn.1
  have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  generalize hs : (23 / 60 : ℝ) = s at hH
  generalize hτdef : (1 + a) / 3 = τ
  have hτ : 3 * τ = 1 + a := by linarith only [hτdef]
  have hy := leastPositive_actualPeriod hP (by linarith)
  have htop := T7.topTriple_le_of_cover hP h420 hy (t := τ) (c := s)
    hτ.le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hdiff := profile_sub_le hP.toIsProfile (show τ ≤ s by linarith)
  have hmono := profile_monotone hP.toIsProfile
  have hbottom := hmono (show τ - a ≤ s - a by linarith)
  simp only [windowMass] at htop
  have hp : 1 / 30 < P (s - a) := by linarith
  have hp₀ : 0 < P (s - a) := by linarith
  have hc₀ : 0 ≤ s - a := by linarith
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hpair := A2.windowPairCap_least hP h420 (by rwa [hs]) (by linarith)
    (s - a) (s - a) hc₀ hc₀ (by linarith)
  simp only [windowMass, hzero (s - a - a) (by linarith), sub_zero] at hpair
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, -, hw, hw', hb, hspan, hev, hfill⟩ :=
    T3.prefixLevBlock_mem hP hc₀ hp₀
  have hprod : d * j ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by
      exact_mod_cast (show 4 ≤ d * j by omega)
    have := mul_le_mul_of_nonneg_right h' hp₀.le
    linarith
  have hdj := Nat.le_mul_of_pos_right d (show 0 < j by omega)
  have hjd := Nat.le_mul_of_pos_left j (show 0 < d by omega)
  have hd₃ := hdj.trans hprod
  have hj₃ := hjd.trans hprod
  have hd₆ : d ∣ 6 := by interval_cases d <;> decide
  have hmod : ∀ᶠ n : ℕ in U, (n : ZMod d) = 6 * ρ := h4620.mono fun n hn => by
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd₆.trans ((by norm_num : 6 ∣ 4620).trans hn))]
    have hcast : (6 : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff 6 d).mpr hd₆
    rw [hcast, zero_mul]
  have hsix (hlo : 6 * a + 2 * j * (b - a) - j * (j + 1) * d * P (s - a) < 1)
      (hhi : 1 < 6 * a + (6 - 2 * j) * (b - a) + j * (j + 1) * d * P (s - a)) :
      False := by
    have hf := hfill 6 (by omega) 1 1 hlo hhi
    obtain ⟨n, ⟨hn, hρ⟩, hnot⟩ := ((hf.and hmod).and hP.omits).exists
    exact hnot (hn n hρ (by simp) (by simp))
  rcases eq_or_lt_of_le hj with hj₁ | hj₂
  · subst j
    interval_cases d
    all_goals
      apply hsix <;>
        norm_num at hw hw' ⊢ <;>
        linarith
  have hd₁ : d = 1 := by
    by_contra! h
    have hm := Nat.mul_le_mul (show 2 ≤ d by omega) (show 2 ≤ j by omega)
    omega
  subst d
  simp only [Nat.cast_one, one_mul] at hw hw'
  have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj₂
  have hw₂ : 2 * P (s - a) ≤ b - a :=
    (mul_le_mul_of_nonneg_right hjR hp₀.le).trans hw
  have hb₀ : 0 < b := by linarith
  have hperiod : IsActualPeriod U S y b :=
    ⟨hev.mono fun _ hn => (mem_prefixMembers.mp hn.1).2, hb, hb₀⟩
  have hdouble := donorDouble hP hc₀ hp₀ (d := 1) le_rfl hb hspan
    (hev.mono fun _ hn => ⟨hn.2.2.2.1, hn.1, hn.2.2.2.2⟩) (hev.mono fun _ hn => hn.2.2.1)
  simp only [Nat.cast_one, div_one, min_eq_left (show 3 * P (s - a) ≤ P (s - a) + (b - a) by
    linarith only [hw₂])] at hdouble
  generalize hT : 1 + b - 2 * s = T
  have hsT : s ≤ T := by linarith
  let t : Fin 3 → ℝ := ![s, s, T]
  have htsum : ∑ i, t i = 1 + b := by simp [t, Fin.sum_univ_three]; linarith only [hT]
  have htr := T7.triple_le_of_donorStep hP h420 hperiod (d := 1) (by decide) (by decide)
    (by linarith) hb
    (hev.mono fun _ hn =>
      ⟨hn.2.2.2.1, fun z hz => ⟨(mem_prefixMembers.mp hz).2,
        (Finset.mem_Icc.mp (hn.2.2.2.2 hz)).2⟩, hn.2.2.1⟩)
    t (by intro i; fin_cases i <;> simp [t] <;> linarith)
    htsum.le (by rw [htsum]; linarith)
  have htr : windowMass P b s + windowMass P b s + windowMass P b T ≤ b := by
    simpa [t, Fin.sum_univ_three] using htr
  simp only [windowMass] at htr
  rw [show T - b = 1 - 2 * s by linarith only [hT]] at htr
  have hbound₁ := profile_sub_le hP.toIsProfile (show a ≤ s - b by linarith)
  rw [hzero a le_rfl] at hbound₁
  have hbound₂ := hmono (show 1 - 2 * s ≤ s - a by linarith)
  have hbound₃ := hmono (show s - a ≤ 2 * a by linarith)
  have hshell : P (2 * b) - P T ≤ max 0 (b + 2 * s - 1) := by
    rcases le_total (2 * b) T with h | h
    · linarith [hmono h, le_max_left 0 (b + 2 * s - 1)]
    · linarith [profile_sub_le hP.toIsProfile h, le_max_right 0 (b + 2 * s - 1)]
  have hmass : 3 * P (s - a) + 2 * P s ≤ 2 * s - 2 * a - b + max 0 (b + 2 * s - 1) := by
    linarith only [hdouble, htr, hbound₁, hbound₂, hbound₃, hshell]
  rcases le_or_gt (1 - 2 * s) b with h | h
  · rw [max_eq_right (by linarith)] at hmass
    linarith
  · rw [max_eq_left (by linarith)] at hmass
    have hj₂' : j = 2 := by
      by_contra! hjne
      have hj₃' : j = 3 := by omega
      rw [hj₃'] at hw
      norm_num at hw
      linarith
    have hblock : 1 ≤ 6 * a + 4 * (b - a) - 6 * P (s - a) := by
      by_contra! hsmall
      exact hsix (by norm_num [hj₂']; linarith) (by norm_num [hj₂']; linarith)
    linarith

end Erdos361.Row4
