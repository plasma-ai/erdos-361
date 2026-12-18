module

public import Erdos361.Exact.EighthRampTransfer
public import Erdos361.Exact.EighthPlateauTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The three alternatives at the left endpoint of the order-eleven ramp -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- In the absence of a dense progression, the gap to the right
allows the two plateau alternatives at the endpoint itself. -/
theorem eighth_ramp_left_stable {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (91 / 240)))
    (hc : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      EighthRampData U S P a (91 / 240) → EighthPlateauShape P) :
    ∀ᶠ n in atTop, 420 ∣ n → ¬ 11 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      4 * M n ≤ 11 * (A.card + 100) + 6 * (n / 10) →
        10 ^ 12 * ((multiplesInInterval (M n) 11 \ A).card + 1) ≤ n / 10 ∨
        10 ^ 10 * (Ioc (n / 4) (n / 3) \ A).card ≤ n ∨
        10 ^ 10 * (Ioc (n / 9) (n / 8) \ A).card ≤ n := by
  apply eighth_ramp_stable le_rfl (by norm_num) hM (fun n A =>
    10 ^ 10 * (Ioc (n / 4) (n / 3) \ A).card ≤ n ∨
    10 ^ 10 * (Ioc (n / 9) (n / 8) \ A).card ≤ n)
  intro U S P a A D hfull
  have hU := D.hP.le_atTop
  have hroom : ∀ᶠ n in U, n / 3 < M n ∧ 5 * M n ≤ 2 * n :=
    hU (eighth_plateau_room (by norm_num) (by norm_num) hM)
  have hratio (i : ℕ) (hi : 0 < i) :
      Tendsto (fun n : ℕ => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
    simpa using (final_ratio_limit (i := 1) hi).mono_left hU
  rcases hc D with h | h
  · have ht := hfull (hratio 4 (by decide)) (hratio 3 (by decide))
      (hroom.mono fun _ hr => by omega) (by norm_num; linarith)
    filter_upwards [eventual_linear_bound one_pos hU ht (10 ^ 10) 0] with n hn
    exact Or.inl (by simpa using hn)
  · have ht := hfull (hratio 9 (by decide)) (hratio 8 (by decide))
      (hroom.mono fun _ hr => by omega) (by norm_num; linarith)
    filter_upwards [eventual_linear_bound one_pos hU ht (10 ^ 10) 0] with n hn
    exact Or.inr (by simpa using hn)

end Erdos361.Reciprocal
