module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row24CapOrders.Cover
import Erdos361.Certificates.Row24CapRanks.Cover
import Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.UpperBound.General.TruncatedPairs
public import Erdos361.UpperBound.Rows.Row24.Cap
public import Erdos361.Exact.FinalModElevenRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The truncated pair cap at equality

Use a slightly smaller tail ceiling for strictness in the small orders.
In the larger orders raise the least scale in the rank envelope to
decrease its zero-class term strictly.
-/

@[expose] public section

open Filter Set
open scoped Pointwise

namespace Erdos361.Reciprocal

open Certificates.Row24CapOrders Certificates.Row24CapRanks

open MeasureTheory

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem classRankStep_scale {lo hi : ℝ} (h : lo ≤ hi) (c t : ℝ) :
    classRankStep 105 201 399 40 lo c t ≤ classRankStep 105 201 399 40 hi c t := by
  classical
  unfold classRankStep
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact h.trans (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem hx)

/-- An odd positive order missing a multiple of 420 is nine, eleven, thirteen, or at least
seventeen. -/
private theorem capOrders {e : ℕ} (he : 0 < e) (ho : Odd e) (hdiv : ¬ e ∣ 420) :
    e = 9 ∨ e = 11 ∨ e = 13 ∨ 17 ≤ e := by
  by_cases h : 17 ≤ e
  · exact Or.inr (Or.inr (Or.inr h))
  · have hlt := Nat.lt_of_not_ge h
    interval_cases e
    all_goals norm_num [Nat.odd_iff] at ho
    all_goals norm_num at hdiv
    all_goals norm_num

/-- A tail from a lower height is a tail from a higher one. -/
private theorem labelTail_raise {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    {c : ZMod e} {C C' : ℝ} (hCC : C ≤ C') (h : LabelTail U S e c C) : LabelTail U S e c C' := by
  intro ε hε
  exact (h ε hε).mono fun n hn z hz hcut =>
    hn z hz ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hcut)

set_option maxHeartbeats 800000 in
/-- The pair cap on each cell with a slightly smaller tail ceiling. -/
theorem final_eleven_cap (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (heq : P s = (5 * s - 1) / 11)
    (hNo : ¬ LabelTail U S 11 0 (1 - 2 * s)) {C a₀ : ℝ}
    (hcell : (C, a₀) ∈ Row24.capCells) (ha₀ : a₀ < a) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : 2 * (u + v) ≤ 1 + a)
    (htot : u + v - 3 * a / 2 ≤ C - 1 / 10000) :
    windowMass P a u + windowMass P a v ≤ a / 2 := by
  have hB : 0 < P s := by linarith
  have hcell' : C = 23 / 50 ∧ a₀ = 1 / 400 ∨ C = 7 / 15 ∧ a₀ = 3 / 400 ∨
      C = 47 / 100 ∧ a₀ = 9 / 500 := by
    simpa only [Row24.capCells, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
      using hcell
  have hnum : 0 < a₀ ∧ 23 / 50 ≤ C ∧ C ≤ 47 / 100 ∧ a₀ < (1 - C) / 2 ∧ (1 - C) / 2 ≤ 61 / 140 := by
    rcases hcell' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  obtain ⟨ha₀₀, hC₀, hC₁, hbase, hcut⟩ := hnum
  have ha : 0 < a := ha₀₀.trans ha₀
  have has : a < s := by
    by_contra! h
    have := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale s h
    linarith
  have hEven : ∀ᶠ n : ℕ in U, Even n := h420.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  have hy := leastPositive_actualPeriod hP ha
  let lo := min a ((1 - C) / 2)
  have hlo : a₀ < lo := lt_min ha₀ hbase
  have hloa : lo ≤ a := min_le_left _ _
  have hloC : lo ≤ (1 - C) / 2 := min_le_right _ _
  let C' := min (C - 1 / 10000) (1 / 2 - a)
  have hC'C : C' < C := (min_le_left _ _).trans_lt (by linarith)
  have hC'a : C' ≤ 1 / 2 - a := min_le_right _ _
  have hC'0 : 0 ≤ C' := le_min (by linarith) (by linarith)
  have key {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (htot : u + v ≤ C' + 3 * a / 2) :
      windowMass P a u + windowMass P a v ≤ a / 2 := by
    apply truncatedPairCap_of_saturatedWindowCeilings hP hEven hy (by linarith) hB _ hu huv htot
    intro x y e b A B L R _ _ _ he hOdd hb₀ hA₀ hAB hmiss hrank _ _ hsaturated htail
    have hb := hsaturated.mono fun _ hn => hn.1
    have hdiv : ¬ e ∣ 420 := by
      intro hd
      obtain ⟨n, hdn, hbn⟩ := (h420.and hb).exists
      exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hdn)))
    have hT₀ : (0 : ZMod e) ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
    rcases capOrders he hOdd hdiv with h9 | h11 | h13 | he₁₇
    -- Apply the small-order certificate to the enlarged objective.
    all_goals try
      have hsmall : e ∈ ({9, 11, 13} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      obtain ⟨T, Q, μ, hT₀', hTc, hTd, hQd, hQ0, hμ, hrows, hsum⟩ :=
        final_eleven_capRows hP h420 hs₀ hs₁ heq hNo has.le ha ha₀ hC'0 hC'C (by linarith)
          (by linarith) hsmall hb₀ hb
          (hsaturated.mono fun _ hn => hn.2.orderDvd) hT₀ hrank hmiss htail
      have hbound := smallOrders_bound e hsmall hs₀ hs₁ hcell' T Q μ hT₀' hTc hTd hQd hQ0 hμ hrows
      have hle := (div_le_iff₀ (Nat.cast_pos.mpr he)).mp hbound
      rw [← heq, mul_comm (P s)] at hle
      exact (hsum.not_ge hle).elim
    -- Apply the rank certificate at orders `e ≥ 17`.
    have h105 : ∀ᶠ n : ℕ in U, 105 ∣ n := h420.mono fun _ => (by decide : 105 ∣ 420).trans
    have hmiss105 : ¬ e ∣ 105 := fun hd => hdiv (hd.trans (by decide))
    have htailC : ∀ c ∈ A + B, LabelTail U S e c C :=
      fun c hc => labelTail_raise hC'C.le (htail c hc)
    by_cases h199 : e ≤ 199
    · obtain ⟨i, rfl, hq, hrep, hpair, hceil⟩ :=
        boundedRanks_bound he₁₇ h199 hOdd hmiss105 hs₀ hs₁ hcell'
      have hepos : (0 : ℝ) < i.e := Nat.cast_pos.mpr he
      have hle : P s ≤ (5 * s - 1) / 11 - (lo - a₀) / i.e := by
        apply profile_le_of_halfSupport_boundedRankCaps hP (by linarith) (by linarith) hloa
          (by linarith) (by linarith) (by linarith) hb h105 (A + B) hT₀ hrank htailC
          i.arity hq hrep hpair
        intro ν hν
        unfold boundedRankReceiverEnvelope
        rw [div_le_iff₀ hepos, sub_mul, div_mul_cancel₀ _ hepos.ne']
        have hsum : (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
            (s - max lo ((1 - C) / (i.arity j : ℝ)))) ≤
            ∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
              (s - max a₀ ((1 - C) / (i.arity j : ℝ))) :=
          Finset.sum_le_sum fun _ _ => sub_le_sub_left (max_le_max hlo.le le_rfl) _
        rw [max_eq_right hloC]
        have h := hceil ν hν
        rw [max_eq_right hbase.le] at h
        linarith only [h, hsum]
      exact (show False by
        linarith only [hle, heq, div_pos (sub_pos.mpr hlo) hepos]).elim
    · have he201 : 201 ≤ e := by
        obtain ⟨k, hk⟩ := hOdd
        omega
      have hle : P s ≤ (5 * s - 1) / 11 - (lo - a₀) / 201 := by
        apply profile_le_of_halfSupport_largeRankCap (M := 399) (K := 40) hP
          (by linarith) (by linarith) hloa hloC (by linarith) (by linarith)
          (by linarith) (by decide) he201 (by decide) hOdd hb h105 (A + B) hT₀ hrank htailC
        intro z hz
        have hi (x : ℝ) : IntervalIntegrable
            (fun t => s - classRankStep 105 201 399 40 x (1 - C) t) volume 0 z :=
          intervalIntegrable_const.sub
            (classRankStep_monotone 105 201 399 40 x (1 - C)).intervalIntegrable
        have hmono := intervalIntegral.integral_mono_on hz.1 (hi lo) (hi a₀)
          (fun t _ => sub_le_sub_left (classRankStep_scale hlo.le (1 - C) t) s)
        linarith only [largeRanks_bound hs₀ hs₁ hcell' z hz, hmono]
      linarith
  have htot' : u + v ≤ C' + 3 * a / 2 := by
    have : u + v - 3 * a / 2 ≤ C' := le_min htot (by linarith)
    linarith
  rcases le_total u v with huv | hvu
  · exact key hu huv htot'
  · rw [add_comm]
    exact key hv hvu (by linarith)

end Erdos361.Reciprocal
