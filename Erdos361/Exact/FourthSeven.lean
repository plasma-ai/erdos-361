module

public import Erdos361.Exact.SevenFinite
public import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.SevenJoinLarge
import Erdos361.Exact.SevenJoinSmall
import Erdos361.Exact.SevenProfile
import Mathlib.Tactic.Linarith

/-!
# The order-seven ramp between one fifth and 37/150

The translated Lev intervals exclude every minimum above the width
of the last projection window. A dense zero class then supplies both
integer counts, even for endpoints drifting toward a fixed ratio.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The entire open ramp admits the finite hole bound. -/
theorem fourth_seven_stability {s : ℝ} {M : ℕ → ℕ} (hl : 1 / 5 < s) (hu : s < 37 / 150)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      sevenCount (M n) n ≤ A.card →
      1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100) ≤ n := by
  apply seven_stability_of_profile (by linarith) (by linarith) hlim
  intro U S P a hP _ hx hd hm
  have ha : a ≤ s - 1 / 6 := by
    by_contra! h
    exact hu.ne (seven_ramp_large hP (hd.and hx) hl hu.le hm (Or.inl h)).1
  obtain ⟨heq, hfill⟩ := seven_join_ramp_small hP (hd.and hx) hl hu.le hm ha
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) 7
  exact ⟨heq.le, μ, lam, hL, hfill μ lam hL⟩

/-- The two counts use the same prefix, ending at M. -/
theorem fourth_seven_exact {s : ℝ} {M : ℕ → ℕ} (hl : 1 / 5 < s) (hu : s < 37 / 150)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n →
      intervalMaximumSize (M n) n = sevenCount (M n) n + 3 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + sevenCount (M n) n + 1 := by
  filter_upwards [fourth_seven_stability hl hu hlim, eventually_ge_atTop 100000,
    hlim.eventually (lt_mem_nhds hl),
    hlim.eventually (gt_mem_nhds (by linarith : s < 31 / 100))] with n hh hn hlo hhi
  intro h60 h7
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  apply seven_finite h60 h7 _ _ hn (hh h60 h7)
  · exact_mod_cast (show 20 * (n : ℝ) ≤ 100 * M n by linarith)
  · exact_mod_cast (show 100 * (M n : ℝ) ≤ 31 * n by linarith)

end Erdos361.Reciprocal
