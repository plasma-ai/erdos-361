module

public import Erdos361.Exact.RampFiveFinite
public import Erdos361.Exact.OuterReal
import Mathlib.Tactic.Linarith

/-!
# The two outer cases surrounding the third

Across the open intervals (1/4,1/3) and (2/3,3/4), the strict
least-nondivisor bounds cover every target outside the multiples
of twelve. On that progression the next case is the ramp modulo five.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Use the reflected integer prefix at the higher cutoff. -/
noncomputable def thirdOuterValue (c : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊c * n⌋₊
  let N := n - M - 1
  if 12 ∣ n then
    if c < 1 / 2 then rampFiveCount M n + 2
    else n / 2 - N + rampFiveCount N n + 1
  else outerValue c n

private theorem third_outer_nondivisor {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hs : min c (1 - c) < 1 / 3) :
    ∀ᶠ n in atTop, ¬ 12 ∣ n → maximumSizeReal c n = thirdOuterValue c n := by
  filter_upwards [outer_real_exact hc hc', eventually_gt_atTop 0] with n he hn
  intro h12
  have hq : leastNondivisor n ≤ 4 := by
    by_contra! h
    have h₃ : 3 ∣ n := dvd_of_lt_leastNondivisor (by decide) (by omega)
    have h₄ : 4 ∣ n := dvd_of_lt_leastNondivisor (by decide) h
    omega
  have hbound : (leastNondivisor n : ℝ) - 1 ≤ 3 := by
    have h : (leastNondivisor n : ℝ) ≤ 4 := by exact_mod_cast hq
    linarith
  have hq' := mul_le_mul_of_nonneg_right hbound (lt_min hc (sub_pos.mpr hc')).le
  simp only [thirdOuterValue, h12, ite_false]
  exact he ((outer_modulus_iff hc hc' hn).mpr (by linarith))

/-- Convert the two integer endpoints separately. Reflection
subtracts one even when the higher real cutoff is integral. -/
theorem ramp_five_real_of_exact {c : ℝ} (hl : 0 < c) (hu : c < 1 / 2)
    (hramp : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c) →
      ∀ᶠ n in atTop, 12 ∣ n → ¬ 5 ∣ n →
        intervalMaximumSize (M n) n = rampFiveCount (M n) n + 2 ∧
        intervalMaximumSize (n - M n - 1) n = n / 2 - M n + rampFiveCount (M n) n + 1) :
    ∀ᶠ n in atTop, 12 ∣ n → ¬ 5 ∣ n →
      maximumSizeReal c n = thirdOuterValue c n ∧
      maximumSizeReal (1 - c) n = thirdOuterValue (1 - c) n := by
  have hs : 0 < 1 - c := by linarith
  have hs' : 1 - c < 1 := by linarith
  let M (n : ℕ) := ⌊c * n⌋₊
  let N (n : ℕ) := n - ⌊(1 - c) * n⌋₊ - 1
  have hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le hl.le))
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c) := by
    have h := Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_reflectedCutoff_sub_le hs.le hs'.le))
    rwa [sub_sub_cancel] at h
  filter_upwards [hramp M hM, hramp N hN, eventually_gt_atTop 0] with n hleft hright hn
  intro h12 h5
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : ⌊(1 - c) * n⌋₊ < n := (Nat.floor_lt' hn.ne').mpr
    (by simpa using mul_lt_mul_of_pos_right hs' hn')
  have he := (hright h12 h5).2
  rw [show n - N n - 1 = ⌊(1 - c) * n⌋₊ by unfold N; omega] at he
  simp only [thirdOuterValue, h12, ite_true, hu,
    show ¬ 1 - c < 1 / 2 by linarith, ite_false]
  exact ⟨(hleft h12 h5).1, he⟩

/-- It suffices to prove the two integer equalities on the single
remaining progression with least nondivisor five. -/
theorem third_outer_exact_of_ramp {c : ℝ} (hl : 1 / 4 < c) (hu : c < 1 / 3)
    (hramp : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c) →
      ∀ᶠ n in atTop, 12 ∣ n → ¬ 5 ∣ n →
        intervalMaximumSize (M n) n = rampFiveCount (M n) n + 2 ∧
        intervalMaximumSize (n - M n - 1) n = n / 2 - M n + rampFiveCount (M n) n + 1) :
    ∀ᶠ n in atTop, ¬ 60 ∣ n →
      maximumSizeReal c n = thirdOuterValue c n ∧
      maximumSizeReal (1 - c) n = thirdOuterValue (1 - c) n := by
  have hc : 0 < c := by linarith
  have hc' : c < 1 := by linarith
  have hs : 0 < 1 - c := by linarith
  have hs' : 1 - c < 1 := by linarith
  filter_upwards [third_outer_nondivisor hc hc' ((min_le_left _ _).trans_lt hu),
    third_outer_nondivisor hs hs' ((min_le_right _ _).trans_lt (by linarith)),
    ramp_five_real_of_exact hc (by linarith) hramp] with n hlo hhi hr
  intro h60
  by_cases h12 : 12 ∣ n
  · exact hr h12 (by omega)
  · exact ⟨hlo h12, hhi h12⟩

end Erdos361.Reciprocal
