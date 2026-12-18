module

public import Erdos361.Exact.RampFiveFinite
public import Erdos361.Exact.HalfResidues
import Mathlib.Tactic.Linarith

/-!
# The two real cutoffs for the ramp past one third

A multiple of four contributes the site at n / 4. For targets
outside the multiples of six use the residue formula.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Count the model together with the boundary site when it exists. -/
def rampFiveMoreCount (N n : ℕ) : ℕ :=
  rampFiveCount N n + if 4 ∣ n then 1 else 0

/-- On the reflected side use the last integer strictly below n - M. -/
noncomputable def rampFiveMoreValue (c : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊c * n⌋₊
  let N := n - M - 1
  if 6 ∣ n then
    if c < 1 / 2 then rampFiveMoreCount M n + 1
    else n / 2 - N + rampFiveMoreCount N n
  else residueValue c n

/-- The two rounding conventions give sequences with the same limiting
ratio. Combine their thresholds with the two residue thresholds. -/
theorem ramp_five_more_real_of_exact {c : ℝ} (hl : 0 < c) (hu : c < 1 / 2)
    (hramp : ∀ M : ℕ → ℕ, Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c) →
      ∀ᶠ n in atTop, 6 ∣ n → ¬ 5 ∣ n →
        intervalMaximumSize (M n) n = rampFiveMoreCount (M n) n + 1 ∧
        intervalMaximumSize (n - M n - 1) n = n / 2 - M n + rampFiveMoreCount (M n) n) :
    ∀ᶠ n in atTop, ¬ 30 ∣ n →
      maximumSizeReal c n = rampFiveMoreValue c n ∧
      maximumSizeReal (1 - c) n = rampFiveMoreValue (1 - c) n := by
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
  filter_upwards [hramp M hM, hramp N hN, residue_exact hl (by linarith),
    residue_exact hs hs', eventually_gt_atTop 0] with n hleft hright hlo hhi hn
  intro h30
  by_cases h6 : 6 ∣ n
  · have h5 : ¬ 5 ∣ n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt : ⌊(1 - c) * n⌋₊ < n := (Nat.floor_lt' hn.ne').mpr
      (by simpa using mul_lt_mul_of_pos_right hs' hn')
    have he := (hright h6 h5).2
    rw [show n - N n - 1 = ⌊(1 - c) * n⌋₊ by unfold N; omega] at he
    simp only [rampFiveMoreValue, h6, ite_true, hu, show ¬ 1 - c < 1 / 2 by linarith, ite_false]
    exact ⟨(hleft h6 h5).1, he⟩
  · simp only [rampFiveMoreValue, h6, ite_false]
    exact ⟨hlo h6, hhi h6⟩

end Erdos361.Reciprocal
