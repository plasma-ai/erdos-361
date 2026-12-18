module

public import Erdos361.UpperBound.Rows.T7.LevPrefix
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The window prefix cost with scaled conductor ceilings -/

@[expose] public section

open Filter Topology

namespace Erdos361.T7

open Shared

/-- A conductor with `d*C ≥ 1` contributes at most the step-one Lev bound. -/
theorem levBound_div_le_unit {t C : ℝ} {d : ℕ} (ht : 0 < t) (hC : 0 ≤ C) (hd : 0 < d)
    (hCscale : 1 ≤ (d : ℝ) * C) : levBound t C / d ≤ levBound t 1 := by
  let k := ⌊C / t⌋₊
  let j := d * (k + 1) - 1
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hj : j + 1 = d * (k + 1) := by
    have hprod : 0 < d * (k + 1) := Nat.mul_pos hd (Nat.succ_pos k)
    dsimp [j]
    omega
  have hj' : (j : ℝ) + 1 = (d : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hj
  have hden : (j : ℝ) + 2 ≤ ((k : ℝ) + 2) * d := by nlinarith only [hj', hd₁]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hj₁ : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hterm : 1 / ((j : ℝ) + 1) ≤ C / ((k : ℝ) + 1) := by
    apply (div_le_div_iff₀ hj₁ hk).mpr
    rw [hj']
    nlinarith only [mul_le_mul_of_nonneg_right hCscale hk.le]
  have hnum : 0 ≤ 2 * t - C / ((k : ℝ) + 1) := by
    have hindex : C < ((k : ℝ) + 1) * t := (levBound_index ht hC).2
    have hquot : C / ((k : ℝ) + 1) < t := (div_lt_iff₀ hk).mpr (by
      rw [mul_comm]
      exact hindex)
    linarith only [ht, hquot]
  change ((2 * t - C / ((k : ℝ) + 1)) / ((k : ℝ) + 2)) / (d : ℝ) ≤ _
  rw [div_div]
  exact (div_le_div_of_nonneg_left hnum (by positivity) hden).trans
    ((div_le_div_of_nonneg_right (sub_le_sub_left hterm _) (by positivity)).trans
      (levTerm_le_levBound ht zero_le_one j))

/-- The prefix cost from step one and the spacing bound for steps at least 16. -/
noncomputable def windowLev (t : ℝ) : ℝ :=
  if 0 < t then max (levBound t 1) (t / 16) else 0

theorem windowLev_of_nonpos {t : ℝ} (ht : t ≤ 0) : windowLev t = 0 := by
  simp [windowLev, not_lt.mpr ht]

theorem div16_le_windowLev (t : ℝ) : t / 16 ≤ windowLev t := by
  unfold windowLev
  split_ifs with ht
  · exact le_max_right _ _
  · linarith

theorem windowLev_nonneg (t : ℝ) : 0 ≤ windowLev t := by
  unfold windowLev
  split_ifs with ht
  · exact (levBound_pos_le ht zero_le_one).1.le.trans (le_max_left _ _)
  · exact le_rfl

private theorem levTerm_le_windowLev (t : ℝ) (k : ℕ) :
    (2 * t - 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 2) ≤ windowLev t := by
  unfold windowLev
  split_ifs with ht
  · exact (levTerm_le_levBound ht zero_le_one k).trans (le_max_left _ _)
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity])
      (by positivity)

/-- The cost is convex, including across height zero. -/
theorem windowLev_mix {t u θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    windowLev (θ * t + (1 - θ) * u) ≤ θ * windowLev t + (1 - θ) * windowLev u := by
  have hη : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  by_cases h : 0 < θ * t + (1 - θ) * u
  · rw [windowLev, ite_eq_left h]
    apply max_le
    · let k := ⌊1 / (θ * t + (1 - θ) * u)⌋₊
      have heq : levBound (θ * t + (1 - θ) * u) 1 =
          θ * ((2 * t - 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 2)) +
          (1 - θ) * ((2 * u - 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 2)) := by
        unfold levBound
        change (2 * (θ * t + (1 - θ) * u) - 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 2) = _
        ring
      rw [heq]
      exact add_le_add (mul_le_mul_of_nonneg_left (levTerm_le_windowLev t k) hθ₀)
        (mul_le_mul_of_nonneg_left (levTerm_le_windowLev u k) hη)
    · rw [show (θ * t + (1 - θ) * u) / 16 = θ * (t / 16) + (1 - θ) * (u / 16) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (div16_le_windowLev t) hθ₀)
        (mul_le_mul_of_nonneg_left (div16_le_windowLev u) hη)
  · rw [windowLev_of_nonpos (le_of_not_gt h)]
    exact add_nonneg (mul_nonneg hθ₀ (windowLev_nonneg t)) (mul_nonneg hη (windowLev_nonneg u))

/-- Use the common prefix cost when all missing steps have scaled conductor ceilings. -/
theorem profile_le_windowLev_of_conductors {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {D : ℕ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, D ∣ n)
    (hmissing : ∀ d : ℕ, 0 < d → d ≤ 15 → ¬ d ∣ D →
      ∃ C : ℝ, 0 ≤ C ∧ 1 ≤ (d : ℝ) * C ∧ ¬ LabelTail U S d 0 C) : P t ≤ windowLev t := by
  by_cases ht : 0 < t
  · rw [windowLev, ite_eq_left ht]
    have hlarge : t / (((15 : ℕ) : ℝ) + 1) ≤ max (levBound t 1) (t / 16) := by
      rw [show ((15 : ℕ) : ℝ) + 1 = 16 by norm_num]
      exact le_max_right _ _
    apply profile_le_of_levConductors (D := 15) Shared.levLimitingBlock hP ht hlarge
    intro d hd hd₁₅
    by_cases hdiv : d ∣ D
    · obtain ⟨h₁, h₂⟩ := levBound_index ht (C := 1) zero_le_one
      refine ⟨1, ⌊1 / t⌋₊, h₁, h₂, ?_, Or.inl ⟨rfl, hD.mono fun _ => hdiv.trans⟩⟩
      have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
      exact (div_le_self (levBound_pos_le ht zero_le_one).1.le hd₁).trans (le_max_left _ _)
    · obtain ⟨C, hC, hCscale, htail⟩ := hmissing d hd hd₁₅ hdiv
      obtain ⟨h₁, h₂⟩ := levBound_index ht hC
      exact ⟨C, ⌊C / t⌋₊, h₁, h₂, (levBound_div_le_unit ht hC hd hCscale).trans (le_max_left _ _),
        Or.inr htail⟩
  · rw [profile_of_nonpos hP.toIsProfile (le_of_not_gt ht), windowLev_of_nonpos (le_of_not_gt ht)]

end Erdos361.T7
