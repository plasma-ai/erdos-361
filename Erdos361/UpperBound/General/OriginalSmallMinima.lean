module

public import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.General.OrderEightConductor
import Erdos361.UpperBound.General.OrderNineConductor
import Erdos361.UpperBound.General.PhaseEnvelope
import Erdos361.UpperBound.General.PrimeConductorCertificate
import Erdos361.UpperBound.General.TerminalPairs
import Erdos361.UpperBound.Shared.Lev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Short minima at `11/26` -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Erdos361

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The order-eight ceiling at `11/26` follows from the nonzero target residue modulo eight. -/
theorem profile_le_of_original_orderEightConductor (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n : ℕ in U, 4 ∣ n) (htail : LabelTail U S 8 0 (2 / 13)) :
    P (11 / 26) ≤ 5 / 52 := by
  obtain ⟨b, hb⟩ := eventually_targetLabel U 8
  have hb₀ : b ≠ 0 := by
    intro heq
    subst b
    have h := one_le_of_labelTail_target hP hb htail
    norm_num at h
  have hbcast : (b.cast : ZMod 4) = 0 := by
    obtain ⟨n, hbn, hdn⟩ := (hb.and hdiv).exists
    rw [← hbn, ZMod.cast_natCast (by decide : 4 ∣ 8)]
    exact (ZMod.natCast_eq_zero_iff n 4).mpr hdn
  have hcases : ∀ b : ZMod 8, b ≠ 0 → (b.cast : ZMod 4) = 0 → b = 4 := by
    decide +kernel
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 11 / 26) (by norm_num) 8
  have hb₄ := hb.mono fun _ hn => hn.trans (hcases b hb₀ hbcast)
  have h := profile_le_of_orderEightConductor Shared.sumsetGrowth hP hL (by norm_num) hb₄
    (by norm_num) (by norm_num) (by norm_num) htail
  norm_num at h
  exact h

/-- An excess at `11/26` rules out the four short conductors on multiples of 420. -/
theorem original_shortConductors_excluded (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (hB : 37 / 364 < P (11 / 26)) :
    (¬ LabelTail U S 8 0 (2 / 13)) ∧ (¬ LabelTail U S 9 0 (537 / 1820)) ∧
      (¬ LabelTail U S 11 0 (2 / 13)) ∧ (¬ LabelTail U S 13 0 (12 / 91)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro htail
    have h := profile_le_of_original_orderEightConductor hP
      (h420.mono fun _ => (by decide : 4 ∣ 420).trans) htail
    linarith
  · intro htail
    exact hB.not_ge (profile_le_of_original_orderNineConductor Shared.sumsetGrowth hP
      (h420.mono fun _ => (by decide : 3 ∣ 420).trans) htail)
  · intro htail
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    have h := profile_le_of_original_primeConductor_certified (p := 11) (Or.inl rfl)
      Shared.sumsetGrowth hP (by simpa using htail)
    norm_num at h
    linarith
  · intro htail
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    have h := profile_le_of_original_primeConductor_certified (p := 13) (Or.inr rfl)
      Shared.sumsetGrowth hP (by simpa using htail)
    norm_num at h
    linarith

/-- The four conductor exclusions complete the finite list of Lev steps in the inverse bound. -/
private theorem profile_le_of_original_levSteps (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (h₈ : ¬ LabelTail U S 8 0 (2 / 13)) (h₉ : ¬ LabelTail U S 9 0 (537 / 1820))
    (h₁₁ : ¬ LabelTail U S 11 0 (2 / 13)) (h₁₃ : ¬ LabelTail U S 13 0 (12 / 91)) :
    P (1 / 13) ≤ 1 / 182 := by
  apply profile_le_of_levConductors (D := 15) Shared.levLimitingBlock hP
    (by norm_num) (by norm_num)
  intro d hd hd₁₅
  by_cases hdvd : d ∣ 420
  · refine ⟨1, 13, by norm_num, by norm_num, ?_, Or.inl ⟨rfl, h420.mono fun _ => hdvd.trans⟩⟩
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < d)).mpr
    norm_num
    linarith
  · interval_cases d <;> norm_num at hdvd
    · exact ⟨2 / 13, 2, by norm_num, by norm_num, by norm_num, Or.inr h₈⟩
    · exact ⟨537 / 1820, 3, by norm_num, by norm_num, by norm_num, Or.inr h₉⟩
    · exact ⟨2 / 13, 2, by norm_num, by norm_num, by norm_num, Or.inr h₁₁⟩
    · exact ⟨12 / 91, 1, by norm_num, by norm_num, by norm_num, Or.inr h₁₃⟩

/-- At positive profile mass there is eventually a least positive member. -/
private theorem eventually_leastPositive_of_profile_pos {s : ℝ}
    (hP : IsProfile U S P) (hs : 0 < P s) :
    ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n := by
  classical
  filter_upwards [(hP.tendsto s).eventually (lt_mem_nhds hs)] with n hn
  have hcard : 0 < semigroupPrefixCard (S n) ⌊s * n⌋₊ := by
    by_contra! h
    simp [prefixDensity, Nat.eq_zero_of_le_zero h] at hn
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  have hnonempty : {z : ℕ | 0 < z ∧ z ∈ S n}.Nonempty := ⟨m, hm.1.1, hm.2⟩
  exact Nat.sInf_mem hnonempty

/-- The terminal pair cap, expressed as a constant plus one open step. -/
private noncomputable def originalTerminalPairCap (u : ℝ) : ℝ :=
  6 / 11 + (Ioo (537 / 3640) (1 / 6)).indicator (fun _ => (1 / 99 : ℝ)) u

private theorem originalTerminalPairCap_eq (u : ℝ) :
    originalTerminalPairCap u =
      if (537 / 1820 : ℝ) / 2 < u ∧ u < 1 / 6 then 5 / 9 else 6 / 11 := by
  rw [show (537 / 1820 : ℝ) / 2 = 537 / 3640 by norm_num]
  by_cases hu : u ∈ Ioo (537 / 3640 : ℝ) (1 / 6)
  · norm_num [originalTerminalPairCap, indicator_of_mem hu, mem_Ioo.mp hu]
  · have h : ¬ (537 / 3640 < u ∧ u < 1 / 6) := hu
    rw [originalTerminalPairCap, indicator_of_notMem hu, ite_eq_right h, add_zero]

private theorem originalTerminalPairStep_integrable :
    IntervalIntegrable ((Ioo (537 / 3640 : ℝ) (1 / 6)).indicator (fun _ => (1 / 99 : ℝ)))
      volume (1 / 13) (1 / 4) := by
  have h : (1 / 13 : ℝ) ≤ 1 / 4 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
  exact (intervalIntegrable_const (c := (1 / 99 : ℝ)) (μ := volume) (a := 1 / 13)
    (b := 1 / 4)).1.indicator measurableSet_Ioo

private theorem originalTerminalPairCap_integrable :
    IntervalIntegrable originalTerminalPairCap volume (1 / 13) (1 / 4) :=
  intervalIntegrable_const.add originalTerminalPairStep_integrable

private theorem integral_originalTerminalPairCap :
    (∫ u in (1 / 13 : ℝ)..(1 / 4), originalTerminalPairCap u) = 102269 / 1081080 := by
  have h : (1 / 13 : ℝ) ≤ 1 / 4 := by norm_num
  have hsub : Ioo (537 / 3640 : ℝ) (1 / 6) ⊆ Ioc (1 / 13) (1 / 4) := fun _ hu =>
    ⟨lt_trans (by norm_num) hu.1, (hu.2.trans (by norm_num)).le⟩
  unfold originalTerminalPairCap
  rw [intervalIntegral.integral_add intervalIntegrable_const originalTerminalPairStep_integrable,
    intervalIntegral.integral_const, intervalIntegral.integral_of_le h,
    MeasureTheory.integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hsub, setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num)]
  norm_num

/-- The terminal pair cap holds at all complementary cutoffs simultaneously on multiples of 420
with excess at `11/26`. -/
private theorem eventually_originalTerminalPairCaps (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (h₉ : ¬ LabelTail U S 9 0 (537 / 1820))
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n) :
    ∀ᶠ n : ℕ in U, ∀ u ∈ Icc (1 / 13 : ℝ) (1 / 4),
      phaseDensity (S n) n (leastPositive (S n)) u +
        phaseDensity (S n) n (leastPositive (S n)) (1 / 2 - u) ≤ originalTerminalPairCap u := by
  have hpair := eventually_terminalPairCaps_ultrafilter (hx.mono fun _ hn => hn.2)
    (hx.mono fun _ hn => hn.1) hP.omits h420 h₉
  filter_upwards [hpair] with n hn
  intro u hu
  rw [originalTerminalPairCap_eq]
  exact hn u ((by norm_num : (0 : ℝ) ≤ 1 / 13).trans hu.1) hu.2

/-- At `11/26` the Lev prefix, terminal pair integral and rounding allowance give the
short-minimum envelope under the standing excess hypothesis. -/
theorem profile_le_of_original_shortMinima (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (hB : 37 / 364 < P (11 / 26)) :
    P (11 / 26) ≤ 108209 / 1081080 + 3 * a / 8 := by
  obtain ⟨h₈, h₉, h₁₁, h₁₃⟩ := original_shortConductors_excluded hP h420 hB
  have hprefix := profile_le_of_original_levSteps hP h420 h₈ h₉ h₁₁ h₁₃
  have hx := eventually_leastPositive_of_profile_pos hP.toIsProfile
    ((by norm_num : (0 : ℝ) < 37 / 364).trans hB)
  have hpair := eventually_originalTerminalPairCaps hP h420 h₉ hx
  have hhalf : (1 / 2 : ℝ) - 11 / 26 = 1 / 13 := by norm_num
  have hterminal := profile_le_of_terminalPairRows hP (s := 11 / 26) (by norm_num) (by norm_num) hx
    (by rw [hhalf]; exact originalTerminalPairCap_integrable) (by rwa [hhalf])
  rw [hhalf, integral_originalTerminalPairCap] at hterminal
  linarith

/-- An excess on multiples of 420 requires the least positive member to have scale greater than
`1681 / 405405`. -/
theorem original_smallMinima_lt_scale (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (hB : 37 / 364 < P (11 / 26)) :
    1681 / 405405 < a := by
  linarith [profile_le_of_original_shortMinima hP h420 hB]

/-- The prefix bound at `11/26` holds on the entire short-minimum range. -/
theorem profile_le_of_original_smallMinima (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha : a ≤ 1681 / 405405) :
    P (11 / 26) ≤ 37 / 364 :=
  le_of_not_gt fun hB => (original_smallMinima_lt_scale hP h420 hB).not_ge ha

end Erdos361
