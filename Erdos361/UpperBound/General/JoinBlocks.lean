module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Direct block hits at a join cutoff

Under excess `P(σ) > B` the donor has mass `p > c₀ = B - σ + 1/3`. For four donor types a single
Lev word `h D_n` straddles `n` on its class:

* `(1,1)`: `Z₈ > 1` forces `A₈ ≥ 1`, and then `A₇ < 1 < Z₇`;
* `(1,2)`: `A₇ < 1 < Z₇`;
* `(1,3)`: the finite lower end of `7 D_n` is at most `n - 7`, and `Z₇ > 1`;
* `(4,1)`: `8 D_n ⊆ 4ℤ` and `A₈ < 1 < Z₈`.

Each general theorem takes its gates, affine in `a` and `c₀`, as hypotheses. The join
instances at `σ = 59/140`, `B = 1/10`, where `c₀ = 1/84`, check them by `linarith`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The unshifted word: `g_n = 0`. -/
theorem tendsto_zero_div : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) U (𝓝 0) :=
  tendsto_const_nhds.congr fun n => by simp

/-- **Excluding type `(1,1)`.** Under excess at `σ`, with `1/9 ≤ a < 1/4` and `t ≤ σ`, the donor
is not of type `(1,1)` if `8 a + 8 c₀ ≥ 1` and `7 a + 5 (1 - 8 a)/2 + 7 c₀ ≥ 1`, where
`c₀ = B - σ + 1/3`. The inequality `7 a + 2 W - 2 c₀ ≤ 1` for `A₇ < 1` follows from the second
gate and `a ≥ 1/9`. -/
theorem not_donorType_one_one (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {σ B : ℝ} (hB : B < P σ) (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 1 / 4) (ht : (1 + 2 * a) / 3 ≤ σ)
    (hG8 : 1 ≤ 8 * a + 8 * (B - σ + 1 / 3))
    (hZ7 : 1 ≤ 7 * a + 5 * (1 - 8 * a) / 2 + 7 * (B - σ + 1 / 3)) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 1 1 := by
  intro hType
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB ha₁ ha₂.le ht
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, -, hq⟩ := donorType_bounds hP (by linarith) ha₂ hp₀ hType hβ
  have hword (h : ℕ) (hh : 2 ≤ h) := donorWord_omitted hP (by linarith) ha₂ hp₀ hType hβ
    (h := h) (by omega) (Eventually.of_forall fun n => (S n).zero_mem) tendsto_zero_div
    (Eventually.of_forall fun _ => Subsingleton.elim _ _)
  have h8 := hword 8 (by norm_num)
  have h7 := hword 7 (by norm_num)
  push_cast at h8 h7 hlo
  rcases h8 with h8 | h8
  · rcases h7 with h7 | h7 <;> linarith
  · linarith

/-- **Excluding type `(1,2)`.** Under the hypotheses of `not_donorType_one_one` and `c₀ ≥ 0`,
the donor is not of type `(1,2)` if `7 a + 12 c₀ ≥ 1`. The inequality `7 a + 4 W - 6 c₀ ≤ 1` for
`A₇ < 1` follows from it, since `2 c₀ < 2 p ≤ W`. -/
theorem not_donorType_one_two (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {σ B : ℝ} (hB : B < P σ) (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 1 / 4) (ht : (1 + 2 * a) / 3 ≤ σ)
    (hc₀ : 0 ≤ B - σ + 1 / 3) (hZ7 : 1 ≤ 7 * a + 12 * (B - σ + 1 / 3)) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 1 2 := by
  intro hType
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB ha₁ ha₂.le ht
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, -, hq⟩ := donorType_bounds hP (by linarith) ha₂ hp₀ hType hβ
  have h7 := donorWord_omitted hP (by linarith) ha₂ hp₀ hType hβ (h := 7) (by norm_num)
    (Eventually.of_forall fun n => (S n).zero_mem) tendsto_zero_div
    (Eventually.of_forall fun _ => Subsingleton.elim _ _)
  push_cast at h7 hlo
  rcases h7 with h7 | h7 <;> linarith

/-- **Excluding type `(4,1)`.** Under the hypotheses of `not_donorType_one_one`, the donor is
not of type `(4,1)` if `8 a + 32 c₀ ≥ 1` and `8 a + 2 W - 8 c₀ ≤ 1`. -/
theorem not_donorType_four_one (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {σ B : ℝ} (hB : B < P σ) (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 1 / 4) (ht : (1 + 2 * a) / 3 ≤ σ)
    (hZ8 : 1 ≤ 8 * a + 32 * (B - σ + 1 / 3))
    (hA8 : 8 * a + 2 * ((1 - 7 * a) / 3) - 8 * (B - σ + 1 / 3) ≤ 1) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 4 1 := by
  intro hType
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB ha₁ ha₂.le ht
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, -, hq⟩ := donorType_bounds hP (by linarith) ha₂ hp₀ hType hβ
  have h8 := donorWord_omitted hP (by linarith) ha₂ hp₀ hType hβ (h := 8) (by norm_num)
    (Eventually.of_forall fun n => (S n).zero_mem) tendsto_zero_div (by
      filter_upwards [h420] with n hn
      rw [(ZMod.natCast_eq_zero_iff n 4).mpr (dvd_trans (by norm_num) hn),
        (ZMod.natCast_eq_zero_iff _ 4).mpr (by omega)])
  push_cast at h8 hlo
  rcases h8 with h8 | h8 <;> linarith

/-- **Excluding type `(1,3)`.** Under the hypotheses of `not_donorType_one_one`, the donor is
not of type `(1,3)` if `7 a + 15 c₀ ≥ 1`. The finite lower end of `7 D_n` is at most `n - 7`, so
only `Z₇ = 7 a + w + 12 p > 1` is needed. -/
theorem not_donorType_one_three (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {σ B : ℝ} (hB : B < P σ) (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 1 / 4) (ht : (1 + 2 * a) / 3 ≤ σ)
    (hc₀ : 0 ≤ B - σ + 1 / 3) (hZ7 : 1 ≤ 7 * a + 15 * (B - σ + 1 / 3)) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 1 3 := by
  classical
  intro hType
  obtain ⟨-, hL, hp⟩ := joinDonorEntry hP h420 hB ha₁ ha₂.le ht
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨ρ, -, -, -, hlo, -, hfill, hlim⟩ := donorLevBlock hP (by linarith) ha₂ hp₀ hType hβ
  have hZ := (hlim 7).2
  push_cast at hlo hZ
  have hZ1 : 1 < 7 * a + (7 - 2 * 3) * (β - a) + 3 * (3 + 1) * 1 * P ((1 - 4 * a) / 3) := by
    linarith
  have hhit : ∀ᶠ n in U, n ∈ S n := by
    filter_upwards [hfill 7 (by norm_num), hType, hZ.eventually (lt_mem_nhds hZ1),
      hP.le_atTop (eventually_gt_atTop 0)] with n hfn hTn hZn hn
    set lo := leastPositive (S n)
    set hi := (donor (S n) n).sup id
    set N := (donor (S n) n).card
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hκ : (hi - lo - 1) / (N - 2) = 3 := by simpa [levParameter] using hTn.2
    have hγ : levEndpoint (hi - lo) N = 3 * (2 * (hi - lo) - 2 - 4 * (N - 2)) := by
      unfold levEndpoint levParameter
      rw [hκ]
    have hN : 0 < N - 2 := by
      rcases Nat.eq_zero_or_pos (N - 2) with h0 | h0
      · rw [h0, Nat.div_zero] at hκ
        exact absurd hκ (by norm_num)
      · exact h0
    have h₁ : 3 * (N - 2) ≤ hi - lo - 1 := by
      have := Nat.div_mul_le_self (hi - lo - 1) (N - 2)
      rw [hκ] at this
      linarith
    have h₂ : hi - lo - 1 < 4 * (N - 2) := by
      have h4 : (hi - lo - 1) / (N - 2) < 4 := by rw [hκ]; norm_num
      rw [Nat.div_lt_iff_lt_mul hN] at h4
      linarith
    have hcut := donorSup_le_cutoff (S n) n
    unfold donorCutoff at hcut
    have hlow : 7 * lo + 1 * levEndpoint ((hi - lo) / 1) N ≤ n := by
      rw [Nat.div_one, hγ]
      omega
    have hhigh : n + 1 * levEndpoint ((hi - lo) / 1) N ≤ 7 * hi := by
      have : (n : ℝ) + ((1 * levEndpoint ((hi - lo) / 1) N : ℕ) : ℝ) < ((7 * hi : ℕ) : ℝ) := by
        rw [← sub_div, lt_div_iff₀ hn'] at hZn
        push_cast at hZn ⊢
        linarith
      exact_mod_cast this.le
    exact mem_of_mem_nsmul (fun x hx => (Finset.mem_filter.mp hx).2)
      (hfn n (Subsingleton.elim _ _) hlow hhigh)
  obtain ⟨n, hn, hn'⟩ := (hhit.and hP.omits).exists
  exact hn' hn

/-- **Direct block tests at the join.** At `σ = 59/140`, `B = 1/10` on eventual multiples of 420
with excess and `23/196 ≤ a ≤ 25/196`, the donor is not of type `(1,3)`; not `(1,1)` for
`a ≤ 19/156`; not `(1,2)` for `a ≥ 6/49`; and not `(4,1)` for `a ≤ 9/70`. -/
theorem not_donorType_join (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : 1 / 10 < P (59 / 140)) (ha₁ : 23 / 196 ≤ a) (ha₂ : a ≤ 25 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 1 3 ∧ (a ≤ 19 / 156 → ¬ DonorType U S 1 1) ∧
      (6 / 49 ≤ a → ¬ DonorType U S 1 2) ∧ (a ≤ 9 / 70 → ¬ DonorType U S 4 1) := by
  refine ⟨not_donorType_one_three hP h420 hB ?_ ?_ ?_ ?_ ?_ hβ,
    fun h => not_donorType_one_one hP h420 hB ?_ ?_ ?_ ?_ ?_ hβ,
    fun h => not_donorType_one_two hP h420 hB ?_ ?_ ?_ ?_ ?_ hβ,
    fun h => not_donorType_four_one hP h420 hB ?_ ?_ ?_ ?_ ?_ hβ⟩ <;> linarith

end Erdos361
