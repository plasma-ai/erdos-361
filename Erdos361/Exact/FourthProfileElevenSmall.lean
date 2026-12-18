module

public import Erdos361.UpperBound.Rows.Row19.Assembly
public import Erdos361.UpperBound.Rows.Row19.PairedSmall
public import Erdos361.UpperBound.Rows.Row19.ReceiverWindows
import Erdos361.Exact.FourthProfileElevenSmallLiteral
import Erdos361.UpperBound.Anchors.HalfFullTail
import Erdos361.UpperBound.Anchors.ReceiverComplete
import Erdos361.UpperBound.General.OccupiedFiberCost
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.PrimeConductorCertificate
import Erdos361.UpperBound.Rows.Row19.Deletion
import Erdos361.UpperBound.Rows.Row19.TopFeeLimit
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Equality on the lower order-eleven ramp at small minimum scales

At orders from thirteen to forty-seven, completing the square in
the number of surviving labels gives a strict bound at all four
corners. At order eleven equality forces the zero label to be full.

The receiver bounds for orders 39 and 51 have a positive margin.
They exclude the receiver windows even at equality with the ramp.
The integral estimate excludes positive scales, and deletion
reduces scale zero to a small positive scale.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row19 Anchors

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem large_guard_lt {e k : ℕ} {D : ℝ} (he : 13 ≤ e) (he' : e ≤ 47)
    (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (hD : 0 ≤ D) (hD' : D ≤ 1 / 4) :
    max (s - D / 2) (D / 2) + k * s - (1 - D) * conductorRank e k < e * ramp s := by
  have hl : (13 : ℝ) ≤ e := by exact_mod_cast he
  have hu : (e : ℝ) ≤ 47 := by exact_mod_cast he'
  let q := conductorRank e k
  have hq (x : ℝ) :
      (k + 1 / 2) * x - (e - 1) / 2 * x ^ 2 - 1 / 96 ≤ q := by
    dsimp [q, conductorRank, primeConductorRankBound]
    rw [ite_eq_right (by omega : e ≠ 8), ite_eq_right (by omega : e ≠ 9)]
    push_cast
    apply (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (e - 1))).mpr
    nlinarith only [sq_nonneg ((k : ℝ) + 1 / 2 - x * (e - 1)), hl]
  have h₁ := le_of_corners (α := 1 + k - 3 * e / 11) (β := q - 1 / 2)
    (γ := q - 3 * e / 110 - 1 / 100) hs hs' hD hD'
    (by linarith only [hl, hu, hq (2 / 9)]) (by linarith only [hl, hu, hq (8 / 27)])
    (by linarith only [hl, hu, hq (19 / 80)]) (by linarith only [hl, hu, hq (19 / 60)])
  have h₂ := le_of_corners (α := k - 3 * e / 11) (β := q + 1 / 2)
    (γ := q - 3 * e / 110 - 1 / 100) hs hs' hD hD'
    (by linarith only [hl, hu, hq (2 / 9)]) (by linarith only [hl, hu, hq (8 / 27)])
    (by linarith only [hl, hu, hq (19 / 80)]) (by linarith only [hl, hu, hq (19 / 60)])
  unfold ramp
  dsimp [q] at h₁ h₂
  rcases le_total (s - D / 2) (D / 2) with h | h
  · rw [max_eq_right h]
    linarith only [h₂]
  · rw [max_eq_left h]
    linarith only [h₁]

private theorem order_of_guard {e : ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (hm : ramp s ≤ P s) (he : e ∈ lowGuards) (htail : LabelTail U S e 0 (1 / 4)) :
    e = 11 := by
  obtain ⟨D, k, hD, hD', hk, hbound⟩ := profile_le_of_conductor (s := s) hP h420
    (conductorOrder_of_mem he) (by linarith) (by norm_num) (by linarith) htail
  have h := (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg e)).trans hbound
  simp only [lowGuards, Finset.mem_insert, Finset.mem_singleton] at he
  have he' : e = 8 ∨ e = 9 ∨ e = 11 ∨ 13 ≤ e := by omega
  rcases he' with rfl | rfl | h₁₁ | hlarge
  · change k ≤ 2 at hk
    rcases max_choice (s - D / 2) (D / 2) with hm | hm <;> rw [hm] at h <;>
      interval_cases k <;> norm_num [conductorRank, ramp] at h <;>
      linarith only [h, hs, hs', hD, hD']
  · change k ≤ 1 at hk
    rcases max_choice (s - D / 2) (D / 2) with hm | hm <;> rw [hm] at h <;>
      interval_cases k <;> norm_num [conductorRank, ramp] at h <;>
      linarith only [h, hs, hs', hD, hD']
  · exact h₁₁
  · exact absurd h (not_le.mpr (large_guard_lt hlarge (by omega) hs hs' hD hD'))

/-- A tail at a guarded order forces a full zero class modulo eleven. -/
theorem fourth_eleven_guard (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (hm : (3 * s - 3 / 10) / 11 ≤ P s)
    (e : ℕ) (he : e ∈ lowGuards) (C : ℝ) (hC : C ≤ 1 / 4) (htail : LabelTail U S e 0 C) :
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s := by
  have ht := labelTail_mono htail hC
  have heq := order_of_guard hP h420 hs hs' (by unfold ramp; linarith) he ht
  subst e
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hs₀ : 0 ≤ s := by linarith
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  obtain ⟨b, hb⟩ := eventually_targetLabel U 11
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs₀ 11
  obtain ⟨K, D, hD, hD', hK, hmiss, htailD⟩ :=
    exists_lastOmittedMultiple U (by decide) hP.le_atTop (by norm_num) ht
  have hz := zeroLabelMass_le_of_lastOmission (by decide) hP.le_atTop hs₀ hL hK hmiss
  have hμs (r : ZMod 11) : μ r ≤ s :=
    (labelMass_le_width (by decide) hP hs₀ hL r).trans (max_le hs₀ (by linarith))
  have hw : ConductorWords s (1 - D) b μ := by
    intro h w _ hpos hsum
    have hrow := labelTailRow hP hL hs₀ (by decide) hb w hpos hD
      (by simpa only [hsum, sub_self] using htailD)
    linarith
  obtain ⟨k, hk, hbound⟩ := prime_mass_le (by linarith) (labelMass_nonneg hL) hμs hw _
    (fun _ h => primeRankLower_certified (Or.inl rfl) h)
  rw [sum_labelMass hP.toIsProfile hL] at hbound
  refine ⟨μ, lam, hL, le_antisymm (hμs 0) ?_⟩
  change k ≤ 10 at hk
  interval_cases k <;> norm_num [primeConductorRankBound] at hbound <;>
    rcases max_choice s D with h | h <;> rw [h] at hz <;>
    linarith only [hbound, hm, hs, hs', hD, hD', hz]

/-- At positive minimum scale all the guarded tails are excluded. -/
theorem fourth_eleven_no_guard (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (hm : (3 * s - 3 / 10) / 11 ≤ P s)
    (e : ℕ) (he : e ∈ lowGuards) (C : ℝ) (hC : C ≤ 1 / 4) (htail : LabelTail U S e 0 C) :
    False := by
  obtain ⟨μ, lam, hL, hμ⟩ := fourth_eleven_guard hP h420 hs hs' hm e he C hC htail
  have h := labelMass_le_width (by decide) hP (by linarith) hL 0
  rw [hμ] at h
  exact (not_lt.mpr h) (max_lt (by linarith) (by linarith))

private theorem receiver_window_false {t : ℝ} {e : ℕ} {T₁ T₂ : ℕ → ℕ}
    (hP : StandingProfile U S P a) (he : e = 39 ∨ e = 51)
    (ha : 1 / 45 ≤ a) (ha' : a ≤ 1 / 25) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (htη : quarterBudget a - s ≤ t) (htH : t ≤ quarterBudget a / 2)
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 (quarterBudget a - t)))
    (hm : ramp s ≤ P s)
    (hwin : ∀ᶠ n in U, ∃ A B v,
      ReceiverWindow (S n) n (leastPositive (S n)) (T₁ n) (T₂ n) e A B v) : False := by
  classical
  have : NeZero e := ⟨by omega⟩
  have he₀ : 0 < e := by omega
  have ha₀ : 0 < a := by linarith
  unfold quarterBudget at htη htH hT₂
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha₀
  have hx₀ : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha₀)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hxS : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n := by
    filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩
  obtain ⟨⟨A, B, v⟩, hABv⟩ := (Ultrafilter.eventually_exists_iff
    (P := fun p n => ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) e p.1 p.2.1 p.2.2)).mp
    (hwin.mono fun n ⟨A, B, v, h⟩ => ⟨(A, B, v), h⟩)
  change ∀ᶠ n in U, ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) e A B v at hABv
  obtain ⟨n₀, -, -, -, h0, hBA, hrank, hmiss, haper, -⟩ := hABv.exists
  have hnum : Anchors.receiverDeficitNumerator e ≤ 4 := by
    rcases he with rfl | rfl <;> decide
  have hat : a ≤ t := by
    refine le_of_tendsto_of_tendsto hx.tendsto hT₁ ?_
    filter_upwards [hABv] with n h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2.1) (Nat.cast_nonneg n)
  have hcost {T : ℕ → ℕ} {w : ℝ} (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 w)) {c : ZMod e}
      (hholes : ∀ᶠ n in U, 11 * windowHoles (S n) (x n) e (T n) c ≤
        Anchors.receiverDeficitNumerator e * (x n / e)) : LabelCost U S e c w := by
    obtain ⟨m, hm, hmw⟩ := labelCost_of_halfFullWindow (S := S) hP.le_atTop he₀ hx.tendsto hT (c := c)
      (by
        filter_upwards [hABv, hholes, hx₀] with n h hn hxn
        have hq : 0 < x n / e := Nat.div_pos (Nat.le_of_dvd hxn h.1) he₀
        have hf := Shared.card_windowFiber_le_div (S := S n) he₀ h.1 (T n) c
        have hnq := Nat.mul_le_mul_right (x n / e) hnum
        unfold windowHoles at hn
        exact ⟨h.1, by omega⟩)
    refine ⟨m, hm, fun ε hε => ?_⟩
    filter_upwards [hmw ε hε] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hbranch : Anchors.ReceiverBranch U S e v A B a t ((1 + a) / 4 - t) :=
    Anchors.receiverBranch_of_windowHoles (x := x) he hP.le_atTop ha₀.le hat (by linarith) hxS
      hx.tendsto hT₁ hT₂ (hABv.mono fun _ h => h.1) (hABv.mono fun _ h => h.2.2.1)
      (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.1) (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.1)
      (fun r hr => hcost hT₂ (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.2 r hr))
      (fun r hr => hcost hT₁ (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.1 r hr))
      (fun r hr => hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.2 r hr)
      (fun r hr => hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.1 r hr)
  have hlong : A.card ≤ Anchors.receiverLongRank e := by
    have hB := Finset.card_pos.mpr ⟨0, h0⟩
    rcases he with rfl | rfl
    · change A.card + B.card = 11 at hrank
      change A.card ≤ 10
      omega
    · change A.card + B.card = 14 at hrank
      change A.card ≤ 13
      omega
  have h := Anchors.g22Receiver_checked hP he (by linarith) (by linarith) hat (by linarith)
    (by ring) hs (by linarith) (by linarith) h0 hBA hrank hlong hmiss haper hbranch
  have hbench : Anchors.subquarterBenchmark s ≤ ramp s :=
    max_le (by unfold ramp; linarith) (by unfold ramp; linarith)
  have hmargin : 0 < Anchors.receiverMargin e := by
    rcases he with rfl | rfl <;> norm_num [Anchors.receiverMargin]
  linarith

/-- The two window masses obey the paired bound when the
conductor and literal tails are excluded. -/
private theorem fourth_eleven_receiver {t : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 45 ≤ a)
    (ha' : a ≤ 1 / 25) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (htη : quarterBudget a - s ≤ t)
    (htH : t ≤ quarterBudget a / 2)
    (hguard : ∀ e ∈ lowGuards, ∀ C : ℝ, C ≤ 1 / 4 → LabelTail U S e 0 C → False)
    (hliteral : ∀ e ∈ ({18, 25, 27} : Finset ℕ), LabelTail U S e 0 (7 / 30) → False)
    (hm : ramp s ≤ P s) :
    windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * (3 / 11) := by
  by_contra! hmass
  have ha₀ : 0 < a := by linarith
  have hb : 0 < quarterBudget a - s := by
    unfold quarterBudget
    linarith
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha₀
  obtain ⟨T₁, T₂, hT₁, hT₂, hT, htrim⟩ := exists_halfWordTrim (m := 2) hP hx (by norm_num)
    (show 0 ≤ t by linarith) (show t ≤ quarterBudget a - t by linarith)
    (by unfold quarterBudget; push_cast; linarith)
  have hR₁ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₁ t hT₁
  have hR₂ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₂ _ hT₂
  have hgap : ∀ᶠ n in U, 0 < ((rowResidues (S n) (x n) (T₁ n)).card : ℝ) / n +
      ((rowResidues (S n) (x n) (T₂ n)).card : ℝ) / n - (x n : ℝ) / n * (3 / 11) :=
    ((hR₁.add hR₂).sub (hx.tendsto.mul tendsto_const_nhds)).eventually
      (lt_mem_nhds (by linarith))
  have hxinf : Tendsto (fun n => (x n : ℝ)) U atTop := by
    refine (hx.tendsto.pos_mul_atTop ha₀ (tendsto_natCast_atTop_atTop.mono_left
      hP.le_atTop)).congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    field_simp
  have hcases : ∀ᶠ n in U, (∃ e ∈ lowGuards ∪ {18, 25, 27}, 0 < e ∧ e ∣ x n ∧
      x n / e < (windowFiber (S n) (x n) e (T₁ n) 0).card +
        (windowFiber (S n) (x n) e (T₂ n) 0).card) ∨
      (∃ A B v, ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) 39 A B v) ∨
      ∃ A B v, ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) 51 A B v := by
    filter_upwards [hgap, htrim, hP.omits, hx.mem, h420, hxinf.eventually_ge_atTop 102,
      hP.le_atTop (eventually_gt_atTop 0)] with n hn htn hno hxn hdn hx102 hn₀
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hstrict : (x n : ℝ) * (3 / 11) < (rowResidues (S n) (x n) (T₁ n)).card +
        (rowResidues (S n) (x n) (T₂ n)).card := by
      rw [← add_div, div_mul_eq_mul_div, sub_pos, div_lt_div_iff_of_pos_right hn'] at hn
      exact hn
    refine threeElevenWindow_cases hxn (by exact_mod_cast hx102)
      (fun z hz hz₀ => Nat.sInf_le ⟨hz₀, hz⟩) hno hdn (hT n) (by omega) ?_
    exact_mod_cast (show (3 : ℝ) * x n < 11 * ((rowResidues (S n) (x n) (T₁ n)).card +
      (rowResidues (S n) (x n) (T₂ n)).card) by linarith)
  rcases Ultrafilter.eventually_or.mp hcases with hE' | hR
  · obtain ⟨e, hE, he⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).mp hE'
    obtain ⟨n, hn⟩ := he.exists
    have hx₀ : ∀ᶠ n in U, 0 < x n := by
      filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha₀)] with n hn
      exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
    have htail := Anchors.labelTail_of_halfFull_windowFibers (α := 0) (β := 0) hP.le_atTop
      (by filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩) hn.1 hx.tendsto hT₁ hT₂
      (by filter_upwards [he] with n hn using hn.2)
    rw [add_zero] at htail
    unfold quarterBudget at htail
    rcases Finset.mem_union.mp hE with hE | hE
    · exact hguard e hE _ (by linarith) htail
    · exact hliteral e hE (labelTail_mono htail (by linarith))
  · rcases Ultrafilter.eventually_or.mp hR with h39 | h51
    · exact receiver_window_false hP (Or.inl rfl) ha ha' hs hs' htη htH hT₁ hT₂ hm h39
    · exact receiver_window_false hP (Or.inr rfl) ha ha' hs hs' htη htH hT₁ hT₂ hm h51

/-- At equality the receiver and conductor alternatives are still excluded. -/
theorem fourth_eleven_paired {t : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 45 ≤ a)
    (ha' : a ≤ 1 / 25) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (htη : quarterBudget a - s ≤ t)
    (htH : t ≤ quarterBudget a / 2) (hm : (3 * s - 3 / 10) / 11 ≤ P s) :
    windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * (3 / 11) :=
  fourth_eleven_receiver hP h420 ha ha' hs hs' htη htH
    (fourth_eleven_no_guard hP h420 (by linarith) hs hs' hm)
    (fun _ he ht => (fourth_eleven_literal hP h420 hs hs' he ht).not_ge hm)
    (by unfold ramp; linarith)

/-- The two upper ranges both leave a strict gap after the rounding fee. -/
private theorem fourth_eleven_envelope (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 50 ≤ a) (hu : a ≤ 23 / 625)
    (hl : 2 / 9 ≤ s) (hr : s ≤ 19 / 80) (hm : (3 * s - 3 / 10) / 11 ≤ P s) : False := by
  have ha₀ : 0 < a := by linarith
  have ha' : a ≤ 1 / 27 := by linarith
  have hguard := fourth_eleven_no_guard hP h420 ha₀ hl hr hm
  have hfee := standingProfile_fourfoldPhaseFee (s := s) hP ha₀ (by linarith) h420
    (by linarith)
  have hint (θ : ℝ) := integral_le_envelope (θ := θ) hP ha₀ ha' hl hr
    (fun t ht => windowMass_le_strip hP h420 ha₀ ha' hl hr (ha₀.le.trans ht.1) ht.2 hguard)
  rcases le_total a (1 / 45) with h | h
  · have h27 (ht : LabelTail U S 27 0 (7 / 30)) : False :=
      (fourth_eleven_literal hP h420 hl hr (by decide) ht).not_ge hm
    have hpair := hint (2 / 7) fun t ht =>
      windowMass_le_capped hP h420 ha h hl hr ht.1 ht.2 hguard h27
    unfold quarterBudget at hpair
    rcases max_choice 0 ((1 + a) / 4 - s - a) with hz | hz <;> rw [hz] at hpair <;>
      linarith only [hfee, hpair, h, hl, hr, hm]
  · have hpair := hint (3 / 11) fun t ht =>
      fourth_eleven_paired hP h420 h (by linarith) hl hr ht.1 ht.2 hm
    unfold quarterBudget at hpair
    rcases max_choice 0 ((1 + a) / 4 - s - a) with hz | hz <;> rw [hz] at hpair <;>
      linarith only [hfee, hpair, hu, hl, hm]

/-- The small-scale part of equality in Row 19 forces a full zero label.
At scale zero deletion costs less than the initial envelope margin. -/
theorem fourth_eleven_small (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (hu : a ≤ 23 / 625) (hl : 2 / 9 ≤ s) (hr : s ≤ 19 / 80)
    (hm : (3 * s - 3 / 10) / 11 ≤ P s) :
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s := by
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  by_contra h
  have hguard (e : ℕ) (he : e ∈ lowGuards) (C : ℝ) (hC : C ≤ 1 / 4)
      (ht : LabelTail U S e 0 C) : False :=
    h (fourth_eleven_guard hP h420 hl hr hm e he C hC ht)
  rcases ha.eq_or_lt with rfl | ha
  · obtain ⟨S', P', hP', -, hsub, hmass⟩ := exists_deletedSubprofile hP (hS.mono fun _ h => h.2)
      (by norm_num : (0 : ℝ) < 1 / 777600)
    have hgap := profile_le_small hP' h420 (by norm_num) (by norm_num) hl hr
      fun e he C hC ht => hguard e he C hC (labelTail_of_le hsub ht)
    unfold ramp at hgap
    linarith only [hgap, hmass s, hm]
  rcases le_total a (1 / 50) with hlow | hhigh
  · have hgap := profile_le_small hP h420 ha hlow hl hr hguard
    unfold ramp at hgap
    linarith only [hgap, hm]
  · exact fourth_eleven_envelope hP h420 hhigh hu hl hr hm

end Erdos361.Reciprocal
