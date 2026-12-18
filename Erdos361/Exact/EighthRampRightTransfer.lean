module

public import Erdos361.Exact.EighthRampTransfer
public import Erdos361.Exact.FifthRiseData
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-five alternative at the right end of the order-eleven ramp -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The two endpoint masses force a full interval. Any interior
point supplies the data for the order-five classification. -/
theorem eighth_ramp_right_data (D : EighthRampData U S P a (27 / 70))
    (ha : 1 / 24 < a) (ht : P (23 / 60) = 1 / 12) :
    ∃ r, FifthRiseData U S P a r (27 / 70) := by
  obtain ⟨r, hl, hu⟩ := exists_between (by norm_num : (23 : ℝ) / 60 < 27 / 70)
  have h₁ := Shared.profile_sub_le D.hP.toIsProfile hl.le
  have h₂ := Shared.profile_sub_le D.hP.toIsProfile hu.le
  have hm := D.hm
  exact ⟨r, D.hP, D.hD.and D.hx, hl, hu, by norm_num, by linarith, by linarith,
    by linarith, by linarith, 23 / 60, le_rfl, hl, by linarith⟩

/-- Transfer the full first band when the multiples of eleven are sparse. -/
theorem eighth_ramp_right_band {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (27 / 70)))
    (D : EighthRampData U S P a (27 / 70)) (hfull : EighthRampFull U M A P)
    (hband : P (1 / 5) - P (1 / 6) = 1 / 30) :
    ∀ᶠ n in U, 10 ^ 20 * (Ioc (n / 6) (n / 5) \ A n).card ≤ n := by
  have hratio (i : ℕ) (hi : 0 < i) :
      Tendsto (fun n : ℕ => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
    simpa using (final_ratio_limit (i := 1) hi).mono_left D.hP.le_atTop
  have hroom : ∀ᶠ n in U, 375 * n ≤ 1000 * M n ∧ 1000 * M n ≤ 390 * n :=
    D.hP.le_atTop (eighth_ramp_room (by norm_num) le_rfl hM)
  have ht := hfull (hratio 6 (by decide)) (hratio 5 (by decide))
    (hroom.mono fun _ hn => by omega) (by norm_num; linarith)
  simpa only [Nat.add_zero, Nat.div_one] using
    eventual_linear_bound one_pos D.hP.le_atTop ht (10 ^ 20) 0

end Erdos361.Reciprocal
