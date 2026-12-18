module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.UpperBound.Rows.T7.WindowLev
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.General.OrderEightConductor
import Erdos361.UpperBound.General.OrderNineConductor
import Erdos361.UpperBound.General.PhaseEnvelope
import Erdos361.UpperBound.General.PrimeConductorCertificate
import Erdos361.UpperBound.General.TerminalPairs
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Lev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 23 at small minima

The order-nine conductor ceiling `2/7` leaves a small terminal occupancy correction on
`(1/7, 1/6)`. At `t = 1/2 - s`, the Lev threshold with step dividing 420 uses arity twelve
and dominates the four exceptional steps. -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Erdos361.Row23

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A zero-label tail from a height below one forces a nonzero target label. -/
private theorem targetLabel_ne_zero {e : ℕ} [NeZero e] {b : ZMod e} {C : ℝ}
    (hP : StandingProfile U S P a) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC : C < 1)
    (htail : LabelTail U S e 0 C) : b ≠ 0 := by
  rintro rfl
  exact hC.not_ge (one_le_of_labelTail_target hP hb htail)

/-- **Prime orders on the ramp.** At a prime order `11` or `13`, an excess excludes the zero-label
tail from any ceiling `C ≤ 1 - 2s` that passes the endpoint checks. -/
private theorem primeTail_excluded {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13) {C : ℝ}
    (hP : StandingProfile U S P a) (hs₀ : 21 / 50 ≤ s) (hB : (5 * s - 1) / 11 < P s)
    (hC : 0 ≤ C) (hC₂ : C ≤ 1 - 2 * s)
    (hcheck : ∀ J ≤ p - 1, max (((J : ℝ) + 1) * s - (primeConductorRankBound p J : ℝ))
      (((J : ℝ) + 1) * s - (primeConductorRankBound p J : ℝ) +
        ((primeConductorRankBound p J : ℝ) - 1) * C) ≤ (p : ℝ) * ((5 * s - 1) / 11)) :
    ¬ LabelTail U S p 0 C := by
  intro htail
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) p
  exact hB.not_ge (profile_le_of_primeConductorRanks Shared.sumsetGrowth hP hL (by linarith) hb
    (targetLabel_ne_zero hP hb (by linarith) htail) hC (by linarith) hC₂ htail
    (primeConductorRankBound p) (fun _ hJ => primeRankLower_certified hp hJ) hcheck)

/-- **Conductor exclusions on the ramp.** On multiples of 420, an excess at
`s ∈ [21/50, 71/168]` excludes zero-label tails of order 8 from `1 - 2s`, of order 9 from
`2/7`, of order 11 from `1 - 2s` and of order 13 from `(3 - 4s)/11`. -/
theorem conductors_excluded (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hB : (5 * s - 1) / 11 < P s) :
    (¬ LabelTail U S 8 0 (1 - 2 * s)) ∧ (¬ LabelTail U S 9 0 (2 / 7)) ∧
      (¬ LabelTail U S 11 0 (1 - 2 * s)) ∧ (¬ LabelTail U S 13 0 ((3 - 4 * s) / 11)) := by
  refine ⟨fun htail => ?_, fun htail => ?_, ?_, ?_⟩
  · -- Order eight: the target label is `4`.
    obtain ⟨b, hb⟩ := eventually_targetLabel U 8
    have hb₀ := targetLabel_ne_zero hP hb (by linarith) htail
    have hbcast : (b.cast : ZMod 4) = 0 := by
      obtain ⟨n, hbn, hdn⟩ := (hb.and h420).exists
      rw [← hbn, ZMod.cast_natCast (by decide : 4 ∣ 8)]
      exact (ZMod.natCast_eq_zero_iff n 4).mpr ((by decide : 4 ∣ 420).trans hdn)
    have hcases : ∀ b : ZMod 8, b ≠ 0 → (b.cast : ZMod 4) = 0 → b = 4 := by
      decide +kernel
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) 8
    have h := profile_le_of_orderEightConductor Shared.sumsetGrowth hP hL (by linarith)
      (hb.mono fun _ hn => hn.trans (hcases b hb₀ hbcast)) (by linarith) (by linarith) le_rfl
      htail
    linarith
  · -- Order nine: the zero label has a tail from `2/7`.
    obtain ⟨b, hb⟩ := eventually_targetLabel U 9
    have hb₀ := targetLabel_ne_zero hP hb (by linarith) htail
    have hbcast : (b.cast : ZMod 3) = 0 := by
      obtain ⟨n, hbn, hdn⟩ := (hb.and h420).exists
      rw [← hbn, ZMod.cast_natCast (by decide : 3 ∣ 9)]
      exact (ZMod.natCast_eq_zero_iff n 3).mpr ((by decide : 3 ∣ 420).trans hdn)
    have hcases : ∀ b : ZMod 9, b ≠ 0 → (b.cast : ZMod 3) = 0 → b = 3 ∨ b = 6 := by
      decide +kernel
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) 9
    refine hB.not_ge (profile_le_of_orderNineConductor Shared.sumsetGrowth hP hL (by linarith)
      (by linarith) hb (hcases b hb₀ hbcast) (by linarith) (by linarith) (by linarith) htail ?_)
    intro H k hkH
    rw [max_eq_right (show (0 : ℝ) ≤ 2 * s - 1 + 2 / 7 by linarith)]
    have hH : H ≤ 3 := by omega
    have hk : k ≤ 3 := by omega
    interval_cases H <;> interval_cases k <;>
      first | omega | (norm_num [orderNineWeightFloor]; linarith)
  · let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    refine primeTail_excluded (p := 11) (Or.inl rfl) hP hs₀ hB (by linarith) le_rfl ?_
    intro J hJ
    refine max_le ?_ ?_ <;> interval_cases J <;> norm_num [primeConductorRankBound] <;> linarith
  · let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    refine primeTail_excluded (p := 13) (Or.inr rfl) hP hs₀ hB (by linarith) (by linarith) ?_
    intro J hJ
    refine max_le ?_ ?_ <;> interval_cases J <;> norm_num [primeConductorRankBound] <;> linarith

/-- The common Lev cost bounds the prefix at every height on the full ramp. -/
theorem profile_le_windowLev {t : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : (5 * s - 1) / 11 < P s) :
    P t ≤ T7.windowLev t := by
  obtain ⟨h₈, h₉, h₁₁, h₁₃⟩ := conductors_excluded hP h420 hs₀ hs₁ hex
  apply T7.profile_le_windowLev_of_conductors hP h420
  intro d hd hd₁₅ hdiv
  interval_cases d <;> norm_num at hdiv
  · exact ⟨1 - 2 * s, by linarith, by norm_num; linarith, h₈⟩
  · exact ⟨2 / 7, by norm_num, by norm_num, h₉⟩
  · exact ⟨1 - 2 * s, by linarith, by norm_num; linarith, h₁₁⟩
  · exact ⟨(3 - 4 * s) / 11, by linarith, by norm_num; linarith, h₁₃⟩

/-- The short prefix through `1/2 - s` is bounded by the step-one Lev threshold. -/
theorem shortPrefix_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hB : (5 * s - 1) / 11 < P s) :
    P (1 / 2 - s) ≤ (2 * (1 / 2 - s) - 1 / 13) / 14 := by
  obtain ⟨h₈, h₉, h₁₁, h₁₃⟩ := conductors_excluded hP h420 hs₀ hs₁ hB
  apply profile_le_of_levConductors (D := 15) Shared.levLimitingBlock hP (by linarith)
    (by norm_num; linarith)
  intro d hd hd₁₅
  by_cases hdvd : d ∣ 420
  · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    refine ⟨1, 12, by norm_num; linarith, by norm_num; linarith, ?_,
      Or.inl ⟨rfl, h420.mono fun _ h => hdvd.trans h⟩⟩
    norm_num
    exact div_le_self (by linarith) hd'
  · interval_cases d <;> norm_num at hdvd
    · exact ⟨1 - 2 * s, 2, by norm_num; linarith, by norm_num; linarith,
        by norm_num; linarith, Or.inr h₈⟩
    · exact ⟨2 / 7, 3, by norm_num; linarith, by norm_num; linarith,
        by norm_num; linarith, Or.inr h₉⟩
    · exact ⟨1 - 2 * s, 2, by norm_num; linarith, by norm_num; linarith,
        by norm_num; linarith, Or.inr h₁₁⟩
    · exact ⟨(3 - 4 * s) / 11, 1, by norm_num; linarith, by norm_num; linarith,
        by norm_num; linarith, Or.inr h₁₃⟩

/-- The terminal bound with the order-nine correction. -/
private noncomputable def terminalPairCap (u : ℝ) : ℝ :=
  6 / 11 + (Ioo (1 / 7 : ℝ) (1 / 6)).indicator (fun _ => (1 / 99 : ℝ)) u

private theorem terminalPairCap_eq (u : ℝ) :
    terminalPairCap u = if (2 / 7 : ℝ) / 2 < u ∧ u < 1 / 6 then 5 / 9 else 6 / 11 := by
  rw [show (2 / 7 : ℝ) / 2 = 1 / 7 by norm_num]
  by_cases hu : u ∈ Ioo (1 / 7 : ℝ) (1 / 6)
  · rw [terminalPairCap, indicator_of_mem hu, ite_eq_left (mem_Ioo.mp hu)]
    norm_num
  · have hu' : ¬ (1 / 7 < u ∧ u < 1 / 6) := fun h => hu (mem_Ioo.mpr h)
    rw [terminalPairCap, indicator_of_notMem hu, ite_eq_right hu', add_zero]

private theorem terminalPairStep_integrable (hs : 21 / 50 ≤ s) :
    IntervalIntegrable ((Ioo (1 / 7 : ℝ) (1 / 6)).indicator (fun _ => (1 / 99 : ℝ)))
      volume (1 / 2 - s) (1 / 4) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  exact (intervalIntegrable_const (c := (1 / 99 : ℝ)) (μ := volume) (a := 1 / 2 - s)
    (b := 1 / 4)).1.indicator measurableSet_Ioo

private theorem integral_terminalPairCap (hs : 21 / 50 ≤ s) :
    (∫ u in (1 / 2 - s)..(1 / 4), terminalPairCap u) =
      6 / 11 * (s - 1 / 4) + 1 / 4158 := by
  have h : 1 / 2 - s ≤ 1 / 4 := by linarith
  have hsub : Ioo (1 / 7 : ℝ) (1 / 6) ⊆ Ioc (1 / 2 - s) (1 / 4) := fun _ hu =>
    ⟨lt_trans (by linarith) hu.1, (hu.2.trans (by norm_num)).le⟩
  unfold terminalPairCap
  rw [intervalIntegral.integral_add intervalIntegrable_const (terminalPairStep_integrable hs),
    intervalIntegral.integral_const, intervalIntegral.integral_of_le h,
    MeasureTheory.integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hsub, setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num),
    smul_eq_mul, smul_eq_mul]
  ring

/-- The small-scale Row 23 bound on the entire moving ramp. -/
theorem profile_le_small (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (ha₁ : a ≤ 1 / 400) (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) :
    P s ≤ (5 * s - 1) / 11 := by
  refine le_of_not_gt fun hB => ?_
  have h₉ := (conductors_excluded hP h420 hs₀ hs₁ hB).2.1
  have hprefix := shortPrefix_le hP h420 hs₀ hs₁ hB
  have hy := leastPositive_actualPeriod hP ha
  have hx : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n := by
    filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds ha)] with n hmem hpos
    refine ⟨Nat.pos_of_ne_zero fun h₀ => ?_, hmem⟩
    simp [h₀] at hpos
  have hpair := eventually_terminalPairCaps_ultrafilter (hx.mono fun _ hn => hn.2)
    (hx.mono fun _ hn => hn.1) hP.omits h420 h₉
  have hterminal := profile_le_of_terminalPairRows (χ := terminalPairCap) hP
    (s := s) (by linarith) (by linarith) hx
    (intervalIntegrable_const.add (terminalPairStep_integrable hs₀)) (by
      filter_upwards [hpair] with n hn u hu
      rw [terminalPairCap_eq]
      exact hn u (by linarith [hu.1]) hu.2)
  rw [integral_terminalPairCap hs₀] at hterminal
  linarith

end Erdos361.Row23
