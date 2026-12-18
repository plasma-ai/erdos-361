module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Rows.T7.WindowLev
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.General.OrderEightConductor
import Erdos361.UpperBound.General.OrderNineConductor
import Erdos361.UpperBound.General.PhaseEnvelope
import Erdos361.UpperBound.General.PrimeConductorCertificate
import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Erdos361.UpperBound.General.TerminalPairs
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Lev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 5 at the smallest scales

The conductor and pair estimates establish the short-prefix bound and terminal pair integral on
multiples of 4620, with conductor ceilings at orders eight, nine, and thirteen. -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Erdos361.Row5

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A zero-label tail from a height below one forces a nonzero target label. -/
private theorem targetLabel_ne_zero {e : ℕ} [NeZero e] {b : ZMod e} {C : ℝ}
    (hP : StandingProfile U S P a) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC : C < 1)
    (htail : LabelTail U S e 0 C) : b ≠ 0 := by
  rintro rfl
  exact hC.not_ge (one_le_of_labelTail_target hP hb htail)

/-- The order-thirteen conductor is governed by the exact rank inequalities. -/
private theorem primeTail_excluded {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13) {C : ℝ}
    (hP : StandingProfile U S P a) (hB : 1 / 10 < P (59 / 140))
    (hC : 0 ≤ C) (hC₂ : C ≤ 11 / 70)
    (hcheck : ∀ J ≤ p - 1, max (((J : ℝ) + 1) * (59 / 140) - (primeConductorRankBound p J : ℝ))
      (((J : ℝ) + 1) * (59 / 140) - (primeConductorRankBound p J : ℝ) +
        ((primeConductorRankBound p J : ℝ) - 1) * C) ≤ (p : ℝ) * (1 / 10)) :
    ¬ LabelTail U S p 0 C := by
  intro htail
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 59 / 140) (by linarith) p
  exact hB.not_ge (profile_le_of_primeConductorRanks Shared.sumsetGrowth hP hL (by linarith) hb
    (targetLabel_ne_zero hP hb (by linarith) htail) hC (by linarith) (by linarith) htail
    (primeConductorRankBound p) (fun _ hJ => primeRankLower_certified hp hJ) hcheck)

/-- Excess at the Row 5 cutoff excludes the three short conductors. -/
theorem conductors_excluded (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : 1 / 10 < P (59 / 140)) :
    (¬ LabelTail U S 8 0 (11 / 70)) ∧ (¬ LabelTail U S 9 0 (51 / 175)) ∧
      (¬ LabelTail U S 13 0 (3 / 35)) := by
  refine ⟨fun htail => ?_, fun htail => ?_, ?_⟩
  · -- Order eight: the target label is `4`.
    obtain ⟨b, hb⟩ := eventually_targetLabel U 8
    have hb₀ := targetLabel_ne_zero hP hb (by linarith) htail
    have hbcast : (b.cast : ZMod 4) = 0 := by
      obtain ⟨n, hbn, hdn⟩ := (hb.and h420).exists
      rw [← hbn, ZMod.cast_natCast (by decide : 4 ∣ 8)]
      exact (ZMod.natCast_eq_zero_iff n 4).mpr ((by decide : 4 ∣ 420).trans hdn)
    have hcases : ∀ b : ZMod 8, b ≠ 0 → (b.cast : ZMod 4) = 0 → b = 4 := by
      decide +kernel
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 59 / 140) (by linarith) 8
    have h := profile_le_of_orderEightConductor Shared.sumsetGrowth hP hL (by linarith)
      (hb.mono fun _ hn => hn.trans (hcases b hb₀ hbcast)) (by norm_num) (by norm_num) (by norm_num)
      htail
    linarith
  · -- Order nine: the zero label has a tail from `51/175`.
    obtain ⟨b, hb⟩ := eventually_targetLabel U 9
    have hb₀ := targetLabel_ne_zero hP hb (by linarith) htail
    have hbcast : (b.cast : ZMod 3) = 0 := by
      obtain ⟨n, hbn, hdn⟩ := (hb.and h420).exists
      rw [← hbn, ZMod.cast_natCast (by decide : 3 ∣ 9)]
      exact (ZMod.natCast_eq_zero_iff n 3).mpr ((by decide : 3 ∣ 420).trans hdn)
    have hcases : ∀ b : ZMod 9, b ≠ 0 → (b.cast : ZMod 3) = 0 → b = 3 ∨ b = 6 := by
      decide +kernel
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 59 / 140) (by linarith) 9
    refine hB.not_ge (profile_le_of_orderNineConductor Shared.sumsetGrowth hP hL (by linarith)
      (by linarith) hb (hcases b hb₀ hbcast) (by linarith) (by linarith) (by linarith) htail ?_)
    intro H k hkH
    rw [max_eq_right (show (0 : ℝ) ≤ 2 * (59 / 140) - 1 + 51 / 175 by linarith)]
    have hH : H ≤ 3 := by omega
    have hk : k ≤ 3 := by omega
    interval_cases H <;> interval_cases k <;> first | omega | norm_num [orderNineWeightFloor]
  · let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    refine primeTail_excluded (p := 13) (Or.inr rfl) hP hB (by linarith) (by linarith) ?_
    intro J hJ
    refine max_le ?_ ?_ <;> interval_cases J <;> norm_num [primeConductorRankBound]

/-- The common Lev window cost bounds the prefix at every height on multiples of 4620. -/
theorem profile_le_windowLev {t : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hex : 1 / 10 < P (59 / 140)) : P t ≤ T7.windowLev t := by
  have h420 := h4620.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn
  obtain ⟨h₈, h₉, h₁₃⟩ := conductors_excluded hP h420 hex
  apply T7.profile_le_windowLev_of_conductors hP h4620
  intro d hd hd₁₅ hdiv
  interval_cases d <;> norm_num at hdiv
  · exact ⟨11 / 70, by norm_num, by norm_num, h₈⟩
  · exact ⟨51 / 175, by norm_num, by norm_num, h₉⟩
  · exact ⟨3 / 35, by norm_num, by norm_num, h₁₃⟩

/-- The Lev prefix through `11/140` under excess at the fixed cutoff. -/
theorem shortPrefix_le (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hexcess : 1 / 10 < P (59 / 140)) : P (11 / 140) ≤ 73 / 12740 := by
  have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  obtain ⟨h₈, h₉, h₁₃⟩ := conductors_excluded hP h420 hexcess
  apply profile_le_of_levConductors (D := 15) Shared.levLimitingBlock hP (by norm_num) (by norm_num)
  intro d hd hd₁₅
  by_cases hdvd : d ∣ 4620
  · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    refine ⟨1, 12, by norm_num, by norm_num, ?_, Or.inl ⟨rfl, h4620.mono fun _ h => hdvd.trans h⟩⟩
    norm_num
    exact div_le_self (by norm_num) hd'
  · interval_cases d <;> norm_num at hdvd
    · exact ⟨11 / 70, 2, by norm_num, by norm_num, by norm_num, Or.inr h₈⟩
    · exact ⟨51 / 175, 3, by norm_num, by norm_num, by norm_num, Or.inr h₉⟩
    · exact ⟨3 / 35, 1, by norm_num, by norm_num, by norm_num, Or.inr h₁₃⟩

/-- On multiples of 4620, excluding order nine reduces the terminal cap to `7/13`. -/
private theorem terminalPairCap_4620_of_noOrderNine {S₀ : AddSubmonoid ℕ} {n x U₀ V₀ : ℕ}
    (hxS : x ∈ S₀) (hx : 0 < x) (hn : n ∉ S₀) (h4620 : 4620 ∣ n) (hUV : U₀ ≤ V₀)
    (hbudget : 2 * (U₀ + V₀) ≤ n)
    (h₉ : ∀ A B : Finset (ZMod 9), ¬ SaturatedWindowPair S₀ n x U₀ V₀ 9 A B) :
    (((rowResidues S₀ x U₀).card : ℝ) + (rowResidues S₀ x V₀).card) / x ≤ 7 / 13 := by
  have heven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans h4620)
  refine terminalPairCap_of_saturatedOrders hxS hx hn heven hUV (by omega) (by norm_num) ?_
  intro e A B hsat
  by_cases h : e = 9
  · subst e
    exact (h₉ A B hsat).elim
  have he : 13 ≤ e := by
    by_contra! hlt
    have hpos := hsat.orderPos
    have ho := hsat.orderOdd
    have hnd : ¬ e ∣ 4620 := fun hd => hsat.targetNotDvd (hd.trans h4620)
    interval_cases e <;> norm_num [Nat.odd_iff] at *
  have he' : (13 : ℝ) ≤ e := by exact_mod_cast he
  apply (div_le_iff₀ (by linarith : 0 < 2 * (e : ℝ))).mpr
  linarith

/-- The terminal occupancy bound, with one open interval of possible order-nine saturation. -/
private theorem eventually_terminalPairCaps_4620 (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) (hNoTail : ¬ LabelTail U S 9 0 (51 / 175)) :
    ∀ᶠ n in U, ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 →
      phaseDensity (S n) n (leastPositive (S n)) u +
        phaseDensity (S n) n (leastPositive (S n)) (1 / 2 - u) ≤
        if 51 / 350 < u ∧ u < 1 / 6 then 5 / 9 else 7 / 13 := by
  have hNoNine := eventually_noOrderNine_of_noZeroTail (hx.mono fun _ hn => hn.2)
    (hx.mono fun _ hn => hn.1) hNoTail
  filter_upwards [hx, hP.omits, h4620, hNoNine] with n hxn hno hclass hnoNine
  obtain ⟨hxn, hxnS⟩ := hxn
  have hn420 := (by decide : 420 ∣ 4620).trans hclass
  intro u hu hu₁
  let v := 1 / 2 - u
  let U₀ := ⌊u * n⌋₊
  let V₀ := ⌊v * n⌋₊
  have huv : u ≤ v := by dsimp [v]; linarith
  have hUV : U₀ ≤ V₀ := Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg n))
  have hU : (U₀ : ℝ) ≤ u * n := Nat.floor_le (mul_nonneg hu (Nat.cast_nonneg n))
  have hV : (V₀ : ℝ) ≤ v * n := Nat.floor_le (mul_nonneg (hu.trans huv) (Nat.cast_nonneg n))
  have htotal : 2 * (U₀ + V₀) ≤ n := by
    have hsum := add_le_add hU hV
    rw [show u * (n : ℝ) + v * n = n / 2 by dsimp [v]; ring] at hsum
    exact_mod_cast (show (2 : ℝ) * ((U₀ : ℝ) + V₀) ≤ n by linarith)
  rw [phaseDensity, phaseDensity, ← add_div]
  change (((rowResidues (S n) (leastPositive (S n)) U₀).card : ℝ) +
    (rowResidues (S n) (leastPositive (S n)) V₀).card) / leastPositive (S n) ≤ _
  split
  · exact terminalPairCap_420 hxnS hxn hno hn420 hUV htotal
  · rename_i hmid
    apply terminalPairCap_4620_of_noOrderNine hxnS hxn hno hclass hUV htotal
    intro A B hsat
    by_cases hshort : u ≤ 51 / 350
    · apply hnoNine U₀ V₀ A B ?_ hsat
      have h' := mul_le_mul_of_nonneg_right (show 2 * u ≤ 51 / 175 by linarith)
        (Nat.cast_nonneg n)
      linarith
    · have hlong : 1 / 6 ≤ u := by
        by_contra! h
        exact hmid ⟨lt_of_not_ge hshort, h⟩
      have hV' : 3 * V₀ ≤ n := by
        have h' := mul_le_mul_of_nonneg_right (show 3 * v ≤ 1 by dsimp [v]; linarith)
          (Nat.cast_nonneg n)
        exact_mod_cast (show (3 : ℝ) * V₀ ≤ n by linarith)
      have h₃ : 3 ∣ n := (by decide : 3 ∣ 4620).trans hclass
      have hshift := (hsat.orderNine hxnS hxn hno h₃ (by omega)).1
      omega

private noncomputable def terminalPairCap (u : ℝ) : ℝ :=
  7 / 13 + (Ioo (51 / 350 : ℝ) (1 / 6)).indicator (fun _ => (2 / 117 : ℝ)) u

private theorem terminalPairCap_eq (u : ℝ) :
    terminalPairCap u = if 51 / 350 < u ∧ u < 1 / 6 then 5 / 9 else 7 / 13 := by
  by_cases hu : u ∈ Ioo (51 / 350 : ℝ) (1 / 6)
  · rw [terminalPairCap, indicator_of_mem hu, ite_eq_left (mem_Ioo.mp hu)]
    norm_num
  · rw [terminalPairCap, indicator_of_notMem hu, ite_eq_right (fun h => hu (mem_Ioo.mpr h)), add_zero]

private theorem terminalPairStep_integrable :
    IntervalIntegrable ((Ioo (51 / 350 : ℝ) (1 / 6)).indicator (fun _ => (2 / 117 : ℝ)))
      volume (11 / 140) (1 / 4) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact (intervalIntegrable_const (c := (2 / 117 : ℝ)) (μ := volume) (a := 11 / 140)
    (b := 1 / 4)).1.indicator measurableSet_Ioo

private theorem integral_terminalPairCap :
    (∫ u in (11 / 140 : ℝ)..(1 / 4), terminalPairCap u) = 5692 / 61425 := by
  have h : (11 / 140 : ℝ) ≤ 1 / 4 := by norm_num
  have hsub : Ioo (51 / 350 : ℝ) (1 / 6) ⊆ Ioc (11 / 140) (1 / 4) := fun _ hu =>
    ⟨lt_trans (by norm_num) hu.1, (hu.2.trans (by norm_num)).le⟩
  unfold terminalPairCap
  rw [intervalIntegral.integral_add intervalIntegrable_const terminalPairStep_integrable,
    intervalIntegral.integral_const, intervalIntegral.integral_of_le h,
    MeasureTheory.integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hsub, setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num),
    smul_eq_mul, smul_eq_mul]
  norm_num

/-- The smallest positive scales in Row 5 satisfy the prefix bound. -/
theorem profile_le_small (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 0 < a) (ha₁ : a ≤ 5518 / 1289925) : P (59 / 140) ≤ 1 / 10 := by
  refine le_of_not_gt fun hexcess => ?_
  have h420 := h4620.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have h₉ := (conductors_excluded hP h420 hexcess).2.1
  have hprefix := shortPrefix_le hP h4620 hexcess
  have hy := leastPositive_actualPeriod hP ha
  have hx : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n := by
    filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds ha)] with n hmem hpos
    refine ⟨Nat.pos_of_ne_zero fun h₀ => ?_, hmem⟩
    simp [h₀] at hpos
  have hpair := eventually_terminalPairCaps_4620 hP hx h4620 h₉
  have h₁ : (1 / 2 : ℝ) - 59 / 140 = 11 / 140 := by norm_num
  have hterminal := profile_le_of_terminalPairRows (χ := terminalPairCap) hP
    (s := 59 / 140) (by norm_num) (by norm_num) hx
    (by rw [h₁]; exact intervalIntegrable_const.add terminalPairStep_integrable) (by
      rw [h₁]
      filter_upwards [hpair] with n hn u hu
      rw [terminalPairCap_eq]
      exact hn u (by linarith [hu.1]) hu.2)
  rw [h₁, integral_terminalPairCap] at hterminal
  linarith

end Erdos361.Row5
