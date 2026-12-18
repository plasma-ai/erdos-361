module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.JoinBlocks
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.JoinParity
import Erdos361.UpperBound.General.JoinPeriods
import Erdos361.UpperBound.General.JoinPhasePath
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.General.JoinTernary
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # The join assembly

At `σ = 59/140`, `B = 1/10` on multiples of 420 with excess and `23/196 ≤ a ≤ 25/196`, packing
leaves the eight donor types with `d j ≤ 4`, and only `d j ≤ 3` from `6/49` on. The direct block
hits, the forbidden periods and the reciprocal strips exclude `(1,1)`, `(1,3)` and `(4,1)`
everywhere, `(1,2)` from `5/42` and `(3,1)` from `17/140`. The clipped donor with its recovery
excludes `(1,4)` and `(2,2)`, the phase paths in `Cert11D` exclude `(1,2)` below `5/42`, and the
ternary path in `Cert11A` excludes `(3,1)` below `17/140`. Only `(2,1)` is left
(`donorType_join`), and the parity path excludes it. So `P(59/140) ≤ 1/10` there
(`join_profile_le`): excess would give the donor a limiting maximum and an eventual type. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The donor types left at the join.** At `σ = 59/140`, `B = 1/10` on eventual multiples
of 420 with excess and `23/196 ≤ a ≤ 25/196`, a donor of eventual type `(d, j)` is `(2,1)`. -/
theorem donorType_join (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : 1 / 10 < P (59 / 140)) (ha₁ : 23 / 196 ≤ a) (ha₂ : a ≤ 25 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) {d j : ℕ}
    (hType : DonorType U S d j) :
    d = 2 ∧ j = 1 := by
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨hd, hj, hlo, -, hq⟩ := donorType_bounds hP (by linarith) (by linarith) hp₀ hType hβ
  -- Packing: `d j / 84 < d j p ≤ w ≤ (1 - 7a)/3`.
  have hdj : ((d * j : ℕ) : ℝ) < 28 * (1 - 7 * a) := by
    have hpos : (0 : ℝ) < d * j := by positivity
    have := mul_lt_mul_of_pos_left (show 1 / 84 < P ((1 - 4 * a) / 3) by linarith) hpos
    push_cast
    linarith
  have hdj4 : d * j ≤ 4 := by
    have : ((d * j : ℕ) : ℝ) < 5 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hdj3 (h : 6 / 49 ≤ a) : d * j ≤ 3 := by
    have : ((d * j : ℕ) : ℝ) < 4 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  obtain ⟨h13, h11, h12, h41⟩ := not_donorType_join hP h420 hB ha₁ ha₂ hβ
  obtain ⟨h11s, h12s⟩ := not_donorType_strips_join hP h420 hB (a := a) hβ
  have hd4 : d ≤ 4 := le_trans (Nat.le_mul_of_pos_right d hj) hdj4
  have hj4 : j ≤ 4 := le_trans (Nat.le_mul_of_pos_left j hd) hdj4
  interval_cases d <;> interval_cases j <;> simp only [Nat.reduceMul] at hdj4 hdj3 <;>
    try omega
  -- `omega` closes the sizes above four and the type `(2,1)`.
  · rcases le_or_gt a (19 / 156) with h | h
    · exact absurd hType (h11 h)
    · exact absurd hType (h11s h.le ha₂)
  · rcases lt_or_ge a (5 / 42) with h | h
    · exact absurd hType (not_donorType_one_two_phase hP h420 hB ha₁ h.le hβ)
    · rcases le_or_gt a (6 / 49) with h' | h'
      · exact absurd hType (h12s h h')
      · exact absurd hType (h12 h'.le)
  · exact absurd hType h13
  · rcases le_or_gt a (6 / 49) with h | h
    · exact absurd hType (not_donorType_product_four hP h420 hB ha₁ h hβ (by norm_num))
    · exact absurd (hdj3 h.le) (by norm_num)
  · rcases le_or_gt a (6 / 49) with h | h
    · exact absurd hType (not_donorType_product_four hP h420 hB ha₁ h hβ (by norm_num))
    · exact absurd (hdj3 h.le) (by norm_num)
  · rcases lt_or_ge a (17 / 140) with h | h
    · exact absurd hType (not_donorType_three_one_phase hP h420 hB ha₁ h hβ)
    · exact absurd hType (not_donorType_three_one_join hP h420 hB h ha₂ hβ)
  · exact absurd hType (h41 (by linarith))

/-- **The join assembly.** On eventual multiples of 420 with `23/196 ≤ a ≤ 25/196`,
`P(59/140) ≤ 1/10`. -/
theorem join_profile_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 23 / 196 ≤ a) (ha₂ : a ≤ 25 / 196) : P (59 / 140) ≤ 1 / 10 := by
  by_contra hB
  push Not at hB
  have ha₀ : 0 < a := by linarith
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  unfold shellVacancy at hL hp
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  -- The donor's limiting maximum.
  obtain ⟨β, -, -, hβ⟩ := boundedTendsto U (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n)
    0 1 (by
      filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨by positivity, (div_le_one hn').mpr ?_⟩
      have := donorSup_le_cutoff (S n) n
      unfold donorCutoff at this
      exact_mod_cast (show (donor (S n) n).sup id ≤ n by omega))
  -- The donor's eventual type.
  have hcard := donorCard_tendsto hP ha₀ (by linarith)
  have hext := donor_extrema hcard hp₀
  obtain ⟨d, j, ρ, -, -, -, -, hType, -⟩ := levLimitingBlock U (fun n => donor (S n) n)
    (fun n => leastPositive (S n)) (fun n => (donor (S n) n).sup id) _ a _ hP.le_atTop hext
    hcard hp₀ hP.scale (donorSpan_tendsto hP.scale hβ (hext.mono fun _ h => h.1))
  have hType' : DonorType U S d j := hType.mono fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨rfl, rfl⟩ := donorType_join hP h420 hB ha₁ ha₂ hβ hType'
  exact not_donorType_two_one_join hP h420 hB ha₁ ha₂ hβ hType'

end Erdos361
