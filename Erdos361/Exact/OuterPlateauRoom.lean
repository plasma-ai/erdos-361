module

public import Erdos361.Reciprocal.Definitions
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A common finite margin for both outer plateau bounds -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Once the cutoff has entered the plateau, the width D of the
dense interval accommodates the losses from each of the two counts. -/
theorem outer_plateau_room {m : ℕ} {s : ℝ} {M : ℕ → ℕ}
    (hm : 7 ≤ m) (hl : 1 / (m : ℝ) < s) (hu : s ≤ (m + 2 : ℝ) / (m * (m + 1) : ℝ))
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ D : ℕ, n = m * (m + 1) * D →
      2 * (m * (m + 1)) ≤ n ∧ n / m ≤ M n ∧ M n ≤ (m + 3) * D ∧
      ∀ H : ℕ, (H : ℝ) ≤ ε * n →
        let T := m * (m * (H + m))
        (2 * (m + 1) ^ 5 + m) * T ≤ D ∧ 1000 * (m + 1) * T ≤ D := by
  let C := 2 * (m + 1) ^ 5 + m + 1000 * (m + 1)
  let K := m * (m + 1) * C * m * m
  have hm₀ : 0 < m := by omega
  have hK : 0 < K := by unfold K C; positivity
  have hcut : s < (m + 3 : ℝ) / (m * (m + 1) : ℝ) :=
    hu.trans_lt ((div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith))
  refine ⟨1 / (2 * (K : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (m * (m + 1))), eventually_ge_atTop (2 * K * m),
    eventually_gt_atTop 0, hM.eventually (lt_mem_nhds hl), hM.eventually (gt_mem_nhds hcut)]
    with n hn hbig hn₀ hlow hhigh
  intro D hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  refine ⟨hn, ?_, ?_, ?_⟩
  · have h := (div_lt_div_iff₀ (Nat.cast_pos.mpr hm₀) hnR).mp hlow
    rw [one_mul, mul_comm] at h
    have h' : n < m * M n := by exact_mod_cast h
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_div_le n m).trans h'.le) hm₀
  · have h := (div_lt_div_iff₀ hnR (by positivity : 0 < (m * (m + 1) : ℝ))).mp hhigh
    have h' : M n * (m * (m + 1)) < (m + 3) * n := by exact_mod_cast h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m * (m + 1) by positivity)
    exact h'.le.trans_eq (by rw [hd]; ac_rfl)
  · intro H hh T
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hh
    have hh' : H * (2 * K) ≤ n := by exact_mod_cast hh
    have hc : C * T ≤ D := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < m * (m + 1) by positivity)
      rw [← hd, show m * (m + 1) * (C * T) = K * (H + m) by unfold K T; ac_rfl, Nat.mul_add]
      rw [Nat.mul_comm H, Nat.mul_assoc] at hh'
      rw [Nat.mul_assoc] at hbig
      omega
    unfold C at hc
    rw [Nat.add_mul] at hc
    omega

end Erdos361.Reciprocal
