module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.JoinBlocks
import Erdos361.UpperBound.General.JoinParity
import Erdos361.UpperBound.General.JoinPeriods
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Anchor A4 on `[25/196, 37/280]`

At `u = 59/140`, `B = 1/10` on multiples of 420 with `25/196 ≤ a ≤ 37/280`, the cutoff
`t = (1 + 2a)/3` is at most `u`, so the donor through `q = (1 - 4a)/3` has mass above
`c₀ = 1/84` and packing leaves the types with `d j < 3`. The sevenfold block excludes `(1,2)`,
the word `2 D_n` puts a member at the forbidden period `3/10` for `(2,1)`, and the reciprocal
strips exclude `(1,1)` on the whole range. At `u` the strip inequalities hold below `11/84`.
Above `11/84` the sevenfold block leaves no `(1,1)` donor. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A4

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The step-two donor.** On `[25/196, 37/280]` the word `2 D_n` of a `(2,1)` donor has
members of scale `3/10`, a forbidden period at `u`. -/
theorem not_donorType_two_one_terminal (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 25 / 196 ≤ a)
    (ha₂ : a ≤ 37 / 280) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 2 1 := by
  intro hType
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, hhi, hq⟩ := donorType_bounds hP (by linarith) (by linarith) hp₀ hType hβ
  push_cast at hlo hhi
  obtain ⟨z, hz, hzY⟩ := exists_donorWord_two hP (by linarith) (by linarith) hp₀ hType hβ
    (Y := 3 / 10) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  exact not_period_of_excess hP h420 hB hz hzY (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num)

/-- **The unit donor.** On `[25/196, 37/280]` the reciprocal strips at `σ = u` exclude `(1,1)`;
above `11/84` its gates hold since the sevenfold block leaves no such donor. -/
theorem not_donorType_one_one_terminal (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 25 / 196 ≤ a)
    (ha₂ : a ≤ 37 / 280) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 1 1 := by
  intro hType
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, hhi, hq⟩ := donorType_bounds hP (by linarith) (by linarith) hp₀ hType hβ
  have hw (h : ℕ) (hh : 2 ≤ h) := donorWord_omitted hP (by linarith) (by linarith) hp₀
    hType hβ (h := h) (γ := 0) (by omega) (Eventually.of_forall fun n => (S n).zero_mem)
    (tendsto_const_nhds.congr fun n => by simp)
    (Eventually.of_forall fun _ => Subsingleton.elim _ _)
  have h8 := hw 8 (by norm_num)
  have h7 := hw 7 (by norm_num)
  push_cast at h8 h7 hlo hhi
  set p := P ((1 - 4 * a) / 3)
  have hA8 : 1 ≤ 8 * a + 2 * (β - a - p) := by rcases h8 with h8 | h8 <;> linarith
  have hZ7 : 7 * β - 2 * (β - a - p) ≤ 1 := by rcases h7 with h7 | h7 <;> linarith
  have hmain := profile_le_of_strips hP (by linarith) (by linarith) hp₀ (j := 1)
    (by norm_num) hType hβ (π := p) (g := β - a - p) (σ := 59 / 140) (by linarith)
    (by linarith) (by ring) (fun h => by push_cast; ring) (fun h => by push_cast; ring) hA8
    hZ7 (by linarith) (by linarith)
    (strips_gate_one (by linarith) (by linarith) (by linarith) (by linarith))
    (strips_gate_two (by linarith) (by linarith) (by linarith)) (by linarith)
  linarith

/-- **The donor types on `[25/196, 37/280]`.** Packing leaves `d j < 3`, and the sevenfold
block, the forbidden period and the strips exclude `(1,2)`, `(2,1)` and `(1,1)`. -/
theorem not_donorType_terminal (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : 1 / 10 < P (59 / 140)) (ha₁ : 25 / 196 ≤ a) (ha₂ : a ≤ 37 / 280) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) {d j : ℕ} :
    ¬ DonorType U S d j := by
  intro hType
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨hd, hj, hlo, -, hq⟩ := donorType_bounds hP (by linarith) (by linarith) hp₀ hType hβ
  -- Packing: `d j / 84 < d j p ≤ w ≤ (1 - 7a)/3 ≤ 3/84`.
  have hdj : d * j ≤ 2 := by
    have hpos : (0 : ℝ) < d * j := by positivity
    have := mul_lt_mul_of_pos_left (show 1 / 84 < P ((1 - 4 * a) / 3) by linarith) hpos
    have : ((d * j : ℕ) : ℝ) < 3 := by push_cast; linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hd2 : d ≤ 2 := le_trans (Nat.le_mul_of_pos_right d hj) hdj
  have hj2 : j ≤ 2 := le_trans (Nat.le_mul_of_pos_left j hd) hdj
  interval_cases d <;> interval_cases j <;> simp only [Nat.reduceMul] at hdj <;> try omega
  · exact not_donorType_one_one_terminal hP h420 hB ha₁ ha₂ hβ hType
  · exact not_donorType_one_two hP h420 hB (by linarith) (by linarith) (by linarith)
      (by norm_num) (by linarith) hβ hType
  · exact not_donorType_two_one_terminal hP h420 hB ha₁ ha₂ hβ hType

/-- **A4 on `[25/196, 37/280]`.** On eventual multiples of 420, `P(59/140) ≤ 1/10`. -/
theorem profile_le_terminal (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 25 / 196 ≤ a) (ha₂ : a ≤ 37 / 280) : P (59 / 140) ≤ 1 / 10 := by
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
  exact not_donorType_terminal hP h420 hB ha₁ ha₂ hβ (d := d) (j := j)
    (hType.mono fun _ h => ⟨h.1, h.2.1⟩)

end Erdos361.A4
