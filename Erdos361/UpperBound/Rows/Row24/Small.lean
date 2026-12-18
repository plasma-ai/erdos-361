module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Shared.Basic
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

/-! # Row 24 at small minima

On multiples of 420 with
`s ∈ [61/140, 4/9]`, `t₀ = 1/2 - s` and `0 < a ≤ 1/400`, suppose `P(s) > ρ = (5s - 1)/11`.

* **Conductors.** The excess excludes zero-label tails of order 8 from `1 - 2s`,
  of order 9 from `C₉ = (67 - 82s)/110` (ten checks hold on the ramp, with
  `(H, k) = (2, 1)` an identity), of order 11 from `1 - 2s` and of order 13 from `(3 - 4s)/11`
  (by the rank duals). A target divisible by the order gives the
  same exclusion, since its label is zero.
* **Lev prefix.** Every height `t ≤ t₀` lies below these ceilings, so the Lev bound with `D = 15`
  gives `P(t) ≤ t/16`: a step `d ∣ 420` takes the ceiling `1` with `k = ⌊1/t⌋ ≥ 15`, and the
  steps `8, 9, 11, 13` take the ceiling `t` with `k = 1`.
* **Terminal pairs.** The pair estimate caps the complementary pairs on `[t₀, 1/4]` by `6/11`,
  except `5/9` on `(C₉/2, 1/6)`, and `profile_le_of_original_shortMinima` gives
  `P(s) ≤ t₀/16 + (6/11)(s - 1/4) + (1/99)(1/6 - C₉/2) + 3a/8`.

This is below `ρ` by `853/1330560` at `s = 61/140` and `1027/2851200` at `s = 4/9`, and the
difference is affine in `s`. -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Erdos361.Row24

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A label tail persists at every larger height. -/
private theorem labelTail_mono {e : ℕ} {c : ZMod e} {C C' : ℝ} (hCC : C ≤ C')
    (htail : LabelTail U S e c C) : LabelTail U S e c C' := by
  intro ε hε
  filter_upwards [htail ε hε] with n hn z hz hzC
  exact hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hzC)

/-- A zero-label tail from a height below one forces a nonzero target label. -/
private theorem targetLabel_ne_zero {e : ℕ} [NeZero e] {b : ZMod e} {C : ℝ}
    (hP : StandingProfile U S P a) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC : C < 1)
    (htail : LabelTail U S e 0 C) : b ≠ 0 := by
  rintro rfl
  exact hC.not_ge (one_le_of_labelTail_target hP hb htail)

/-- **Prime orders on the ramp.** At a prime order `11` or `13`, an excess excludes the zero-label
tail from any ceiling `C ≤ 1 - 2s` that passes the endpoint checks. -/
private theorem primeTail_excluded {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13) {C : ℝ}
    (hP : StandingProfile U S P a) (hs₀ : 61 / 140 ≤ s) (hB : (5 * s - 1) / 11 < P s)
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
`s ∈ [61/140, 4/9]` excludes zero-label tails of order 8 from `1 - 2s`, of order 9 from
`(67 - 82s)/110`, of order 11 from `1 - 2s` and of order 13 from `(3 - 4s)/11`. -/
theorem conductors_excluded (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (hB : (5 * s - 1) / 11 < P s) :
    (¬ LabelTail U S 8 0 (1 - 2 * s)) ∧ (¬ LabelTail U S 9 0 ((67 - 82 * s) / 110)) ∧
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
  · -- Order nine: the target label is `3` or `6`, and the ten conductor checks hold.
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
    rw [max_eq_right (show (0 : ℝ) ≤ 2 * s - 1 + (67 - 82 * s) / 110 by linarith)]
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

/-- The Lev bound at a step dividing the target, with ceiling `1` and
`k = ⌊1/t⌋ ≥ 15`, since `16 - (30 - k)(k + 1)t = 16(1 - kt) + t(k - 15)(k + 2) ≥ 0`. -/
private theorem levStep_le {t d : ℝ} {k : ℕ} (ht : 0 < t) (hd : 1 ≤ d) (hk : 15 ≤ k)
    (hkt : (k : ℝ) * t ≤ 1) (hkt' : 1 < ((k : ℝ) + 1) * t) :
    (2 * t - 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 2) / d ≤ t / 16 := by
  have hk' : (15 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₁ : (0 : ℝ) < k + 1 := by positivity
  have hk₂ : (0 : ℝ) < k + 2 := by positivity
  have hinv : 1 / ((k : ℝ) + 1) < t := by rw [div_lt_iff₀ hk₁]; linarith
  have hX : 0 ≤ (2 * t - 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 2) := div_nonneg (by linarith) hk₂.le
  refine (div_le_self hX hd).trans ?_
  have hy : (30 - (k : ℝ)) * t / 16 ≤ 1 / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ hk₁]
    nlinarith [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hk'))
      (show (0 : ℝ) ≤ k + 2 by positivity)]
  rw [div_le_iff₀ hk₂]
  nlinarith

/-- **The Lev prefix on the ramp.** On multiples of 420, an excess at `s ∈ [61/140, 4/9]`
gives `P(t) ≤ t/16` for every `0 < t ≤ 1/2 - s`. -/
theorem levPrefix_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (hB : (5 * s - 1) / 11 < P s) {t : ℝ} (ht₀ : 0 < t)
    (ht : t ≤ 1 / 2 - s) : P t ≤ t / 16 := by
  obtain ⟨h₈, h₉, h₁₁, h₁₃⟩ := conductors_excluded hP h420 hs₀ hs₁ hB
  apply profile_le_of_levConductors (D := 15) Shared.levLimitingBlock hP ht₀ (by norm_num)
  intro d hd hd₁₅
  by_cases hdvd : d ∣ 420
  · have hinv : (0 : ℝ) ≤ 1 / t := by positivity
    refine ⟨1, ⌊1 / t⌋₊, ?_, ?_, levStep_le ht₀ (by exact_mod_cast hd) ?_ ?_ ?_,
      Or.inl ⟨rfl, h420.mono fun _ => hdvd.trans⟩⟩
    · exact (le_div_iff₀ ht₀).mp (Nat.floor_le hinv)
    · exact (div_lt_iff₀ ht₀).mp (Nat.lt_floor_add_one _)
    · exact Nat.le_floor ((le_div_iff₀ ht₀).mpr (by push_cast; linarith))
    · exact (le_div_iff₀ ht₀).mp (Nat.floor_le hinv)
    · exact (div_lt_iff₀ ht₀).mp (Nat.lt_floor_add_one _)
  · interval_cases d <;> norm_num at hdvd
    · exact ⟨t, 1, by norm_num, by push_cast; linarith, by norm_num; linarith,
        Or.inr fun h => h₈ (labelTail_mono (by linarith) h)⟩
    · exact ⟨t, 1, by norm_num, by push_cast; linarith, by norm_num; linarith,
        Or.inr fun h => h₉ (labelTail_mono (by linarith) h)⟩
    · exact ⟨t, 1, by norm_num, by push_cast; linarith, by norm_num; linarith,
        Or.inr fun h => h₁₁ (labelTail_mono (by linarith) h)⟩
    · exact ⟨t, 1, by norm_num, by push_cast; linarith, by norm_num; linarith,
        Or.inr fun h => h₁₃ (labelTail_mono (by linarith) h)⟩

/-- The terminal pair cap on the ramp: `6/11`, plus `1/99` on the order-nine
interval `(C₉/2, 1/6)` with `C₉ = (67 - 82s)/110`. -/
private noncomputable def terminalPairCap (s u : ℝ) : ℝ :=
  6 / 11 + (Ioo ((67 - 82 * s) / 220) (1 / 6)).indicator (fun _ => (1 / 99 : ℝ)) u

/-- The terminal pair cap in the form of `eventually_terminalPairCaps_ultrafilter`. -/
private theorem terminalPairCap_eq (s u : ℝ) :
    terminalPairCap s u =
      if (67 - 82 * s) / 110 / 2 < u ∧ u < 1 / 6 then 5 / 9 else 6 / 11 := by
  rw [show (67 - 82 * s) / 110 / 2 = (67 - 82 * s) / 220 by ring]
  by_cases hu : u ∈ Ioo ((67 - 82 * s) / 220) (1 / 6)
  · rw [terminalPairCap, indicator_of_mem hu, ite_eq_left (mem_Ioo.mp hu)]
    norm_num
  · have h : ¬ ((67 - 82 * s) / 220 < u ∧ u < 1 / 6) := hu
    rw [terminalPairCap, indicator_of_notMem hu, ite_eq_right h, add_zero]

/-- The order-nine step of the terminal pair cap is integrable. -/
private theorem terminalPairStep_integrable (s : ℝ) (hs : 1 / 4 ≤ s) :
    IntervalIntegrable ((Ioo ((67 - 82 * s) / 220) (1 / 6)).indicator (fun _ => (1 / 99 : ℝ)))
      volume (1 / 2 - s) (1 / 4) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  exact (intervalIntegrable_const (c := (1 / 99 : ℝ)) (μ := volume) (a := 1 / 2 - s)
    (b := 1 / 4)).1.indicator measurableSet_Ioo

/-- The terminal pair cap is integrable. -/
private theorem terminalPairCap_integrable (s : ℝ) (hs : 1 / 4 ≤ s) :
    IntervalIntegrable (terminalPairCap s) volume (1 / 2 - s) (1 / 4) :=
  intervalIntegrable_const.add (terminalPairStep_integrable s hs)

/-- The integral of the terminal pair cap over `[1/2 - s, 1/4]`, which holds the step. -/
private theorem integral_terminalPairCap (hs₀ : 61 / 140 ≤ s) :
    (∫ u in (1 / 2 - s)..(1 / 4), terminalPairCap s u) =
      6 / 11 * (s - 1 / 4) + 1 / 99 * (1 / 6 - (67 - 82 * s) / 220) := by
  have h : 1 / 2 - s ≤ 1 / 4 := by linarith
  have hsub : Ioo ((67 - 82 * s) / 220) (1 / 6) ⊆ Ioc (1 / 2 - s) (1 / 4) := fun _ hu =>
    ⟨lt_trans (by linarith) hu.1, (hu.2.trans (by norm_num)).le⟩
  unfold terminalPairCap
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (terminalPairStep_integrable s (by linarith)),
    intervalIntegral.integral_const, intervalIntegral.integral_of_le h,
    MeasureTheory.integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr hsub, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith),
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Zone Z1 of row 24.** On multiples of 420 with `s ∈ [61/140, 4/9]`, a standing profile of
scale `0 < a ≤ 1/400` has `P(s) ≤ (5s - 1)/11`. -/
theorem profile_le_small (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha : 0 < a) (ha₁ : a ≤ 1 / 400) :
    P s ≤ (5 * s - 1) / 11 := by
  by_contra! hB
  have h₉ := (conductors_excluded hP h420 hs₀ hs₁ hB).2.1
  have hprefix := levPrefix_le hP h420 hs₀ hs₁ hB (t := 1 / 2 - s) (by linarith) le_rfl
  have hy := leastPositive_actualPeriod hP ha
  have hx : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n := by
    filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds ha)] with n hmem hpos
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, hmem⟩
    simp [h0] at hpos
  have hpair := eventually_terminalPairCaps_ultrafilter (hx.mono fun _ hn => hn.2)
    (hx.mono fun _ hn => hn.1) hP.omits h420 h₉
  have hterminal := profile_le_of_terminalPairRows hP (s := s) (by linarith) (by linarith) hx
    (terminalPairCap_integrable s (by linarith)) (by
      filter_upwards [hpair] with n hn u hu
      rw [terminalPairCap_eq]
      exact hn u (by linarith [hu.1]) hu.2)
  rw [integral_terminalPairCap hs₀] at hterminal
  linarith

end Erdos361.Row24
