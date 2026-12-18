module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Prefix bound below one sixth on multiples of sixty -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- A step of at least seven gives the bound by spacing. For each smaller
step, the target is divisible by the step and the Lev conductor applies
with parameter at least six. -/
theorem early_plateau_anchor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 6) : P t ≤ t / 7 := by
  rcases ht0.eq_or_lt with rfl | ht
  · simpa using profile_le_self hP.toIsProfile (le_refl (0 : ℝ))
  refine profile_le_of_levConductors (D := 6) levLimitingBlock hP ht (by norm_num) ?_
  intro d hd₀ hd₆
  have hdn : ∀ᶠ n : ℕ in U, d ∣ n := hd.mono fun _ hn => (A9.dvd_sixty hd₀ hd₆).trans hn.1
  let k := ⌊1 / t⌋₊
  have hk : 6 ≤ k := Nat.le_floor (by rw [le_div_iff₀ ht]; norm_num; linarith)
  have hk₆ : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : (k : ℝ) * t ≤ 1 := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hhi : 1 < ((k : ℝ) + 1) * t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  refine ⟨1, k, hlo, hhi, ?_, Or.inl ⟨rfl, hdn⟩⟩
  have hcost : 2 * t - t / 7 * ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_nonneg (sub_nonneg.mpr hk₆)
      (show 0 ≤ ((k : ℝ) + 2) * t by positivity)
    linarith only [hlo, h]
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d))
    (div_le_self (show 0 ≤ t / 7 by positivity) (by exact_mod_cast hd₀ : (1 : ℝ) ≤ d))
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hcost])

end Erdos361.Reciprocal
