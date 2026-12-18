module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Forbidden periods at a join cutoff

A member of scale `Y` with `σ - Y ≤ a` is a period for the pure triple through `σ`, so
`P(σ) ≤ Y/3`. Under excess `P(σ) > B` no member has such a scale when `Y ≤ 3B`. A step-three
donor of parameter one fills an interval of its class around `σ - a` with the word `2 D_n`, so
it supplies such a member. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Forbidden periods.** On eventual multiples of 420 with excess `P(σ) > B`, no members
`z_n ∈ S_n` have scale `Y` with `0 < Y ≤ σ`, `3 σ ≤ 1 + Y`, `Y ≤ 6 (1 - 4 σ + 3 Y)`, `σ - Y ≤ a`
and `Y ≤ 3 B`. -/
theorem not_period_of_excess (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {σ B : ℝ} (hB : B < P σ) {z : ℕ → ℕ} {Y : ℝ} (hz : ∀ᶠ n in U, z n ∈ S n)
    (hzY : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 Y)) (hY : 0 < Y) (hYσ : Y ≤ σ)
    (h3 : 3 * σ ≤ 1 + Y) (h6 : Y ≤ 6 * (1 - 4 * σ + 3 * Y)) (hYa : σ - Y ≤ a)
    (hYB : Y ≤ 3 * B) : False := by
  have htriple := pureTriple U S P a z Y σ hP h420 ⟨hz, hzY, hY⟩ hYσ h3 h6
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (σ - Y) hYa
  rw [windowMass, hzero] at htriple
  linarith

/-- **A forbidden period for type `(3,1)`.** Under excess at `σ` on eventual multiples of 420,
with `1/9 ≤ a < 1/4`, `t ≤ σ`, `c₀ = B - σ + 1/3` and `Y = σ - a`, the donor is not of type
`(3,1)` if `2 a < Y`, `2 q - 6 c₀ ≤ Y ≤ 2 a + 6 c₀`, `3 σ ≤ 1 + Y`, `Y ≤ 6 (1 - 4 σ + 3 Y)` and
`Y ≤ 3 B`. The word `2 D_n` then contains members of scale `Y`. -/
theorem not_donorType_three_one (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {σ B : ℝ} (hB : B < P σ) (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 1 / 4) (ht : (1 + 2 * a) / 3 ≤ σ)
    (h2a : 2 * a < σ - a) (hA2 : 2 * ((1 - 4 * a) / 3) - 6 * (B - σ + 1 / 3) ≤ σ - a)
    (hZ2 : σ - a ≤ 2 * a + 6 * (B - σ + 1 / 3)) (h3 : 3 * σ ≤ 1 + (σ - a))
    (h6 : σ - a ≤ 6 * (1 - 4 * σ + 3 * (σ - a))) (hYB : σ - a ≤ 3 * B) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 3 1 := by
  classical
  intro hType
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB ha₁ ha₂.le ht
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, -, -, hq⟩ := donorType_bounds hP (by linarith) ha₂ hp₀ hType hβ
  obtain ⟨ρ, -, -, hρ, -, -, hfill, hlim⟩ := donorLevBlock hP (by linarith) ha₂ hp₀ hType hβ
  obtain ⟨hAlim, hZlim⟩ := hlim 2
  push_cast at hAlim hZlim
  have hl := hP.le_atTop
  -- The members: the greatest integer of the class of `2 x_n` up to `Y n`.
  set Y := σ - a with hYdef
  set m := fun n : ℕ => ⌊Y * n⌋₊
  set z := fun n : ℕ => 2 * leastPositive (S n) + 3 * ((m n - 2 * leastPositive (S n)) / 3)
  have hm : Tendsto (fun n => (m n : ℝ) / n) U (𝓝 Y) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left
      hl
  have hx₂ : Tendsto (fun n => ((2 * leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (2 * a)) :=
    (hP.scale.const_mul 2).congr fun n => by push_cast; ring
  have hm2 : ∀ᶠ n in U, 2 * leastPositive (S n) ≤ m n := by
    filter_upwards [hx₂.eventually_lt hm h2a, hl (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hn).le
  have hzY : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 Y) := by
    refine tendsto_div_of_abs_sub_le (K := 3) hl ?_
    filter_upwards [hm2] with n hn
    have h₁ : z n ≤ m n := by simp only [z]; omega
    have h₂ : m n ≤ z n + 2 := by simp only [z]; omega
    have hY0 : 0 ≤ Y := by linarith
    have hf₁ : (m n : ℝ) ≤ Y * n := Nat.floor_le (by positivity)
    have hf₂ : Y * n < m n + 1 := Nat.lt_floor_add_one _
    have h₁' : (z n : ℝ) ≤ m n := by exact_mod_cast h₁
    have h₂' : (m n : ℝ) ≤ z n + 2 := by exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  -- The word `2 D_n` contains them.
  have hmem : ∀ᶠ n in U, z n ∈ S n := by
    filter_upwards [hfill 2 le_rfl, hρ, hAlim.eventually_lt hzY (show
      2 * a + 2 * 1 * (β - a) - 1 * (1 + 1) * 3 * P ((1 - 4 * a) / 3) < Y by linarith),
      hzY.eventually_lt hZlim (show
      Y < 2 * a + (2 - 2 * 1) * (β - a) + 1 * (1 + 1) * 3 * P ((1 - 4 * a) / 3) by linarith),
      hl (eventually_gt_atTop 0)] with n hfn hρn hzA hzZ hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    refine mem_of_mem_nsmul (fun x hx => (Finset.mem_filter.mp hx).2) (hfn (z n) ?_ ?_ ?_)
    · simp only [z]
      push_cast
      rw [hρn, show (3 : ZMod 3) = 0 from rfl]
      ring
    · have : ((2 * leastPositive (S n) + 3 * levEndpoint (((donor (S n) n).sup id -
          leastPositive (S n)) / 3) (donor (S n) n).card : ℕ) : ℝ) < z n := by
        have := (div_lt_div_iff_of_pos_right hn').mp hzA
        exact_mod_cast this
      exact_mod_cast this.le
    · have : ((z n : ℕ) : ℝ) + ((3 * levEndpoint (((donor (S n) n).sup id -
          leastPositive (S n)) / 3) (donor (S n) n).card : ℕ) : ℝ) <
          ((2 * (donor (S n) n).sup id : ℕ) : ℝ) := by
        have := hzZ
        rw [← sub_div, div_lt_div_iff_of_pos_right hn'] at this
        push_cast at this ⊢
        linarith
      exact_mod_cast this.le
  exact not_period_of_excess hP h420 hB hmem hzY (by linarith) (by linarith) h3 h6
    (by linarith) hYB

/-- **Forbidden periods at the join.** At `σ = 59/140`, `B = 1/10` on eventual multiples of 420
with excess and `17/140 ≤ a ≤ 25/196`, the donor is not of type `(3,1)`. -/
theorem not_donorType_three_one_join (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 17 / 140 ≤ a)
    (ha₂ : a ≤ 25 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 3 1 :=
  not_donorType_three_one hP h420 hB (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hβ

end Erdos361
