module

public import Erdos361.Exact.FifthReal
public import Erdos361.Exact.FifthSevenFinite
import Erdos361.Exact.FifthSevenLarge
import Erdos361.Exact.FifthSevenSmall
import Erdos361.Exact.SevenProfile
import Mathlib.Tactic.Linarith

/-! # The two order-seven counts from one sixth to one fifth -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The positive minimum case is impossible. The zero minimum
case forces the multiples of seven to have full limiting mass. -/
theorem fifth_seven_stability {s : ℝ} {M : ℕ → ℕ} (hl : 1 / 6 < s) (hu : s < 1 / 5)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      sevenCount (M n) n ≤ A.card →
      1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100) ≤ n := by
  apply seven_stability_of_profile hl (by linarith) hlim
  intro U S P a hP ha hx hd hm
  rcases ha.eq_or_lt with h | h
  · obtain ⟨heq, hfill⟩ := fifth_seven_small hP (hd.and hx) hl hu hm (by linarith)
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) 7
    exact ⟨heq.le, μ, lam, hL, hfill μ lam hL⟩
  exact (fifth_seven_positive hP hd hl hu hm h).elim

/-- Apply the stability theorem separately to the two integer
prefixes, which differ by one when the lower cutoff is integral. -/
theorem fifth_seven_real {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n →
      maximumSizeReal s n = sevenCount ⌊s * n⌋₊ n + 3 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + sevenCount N n + 1 := by
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by linarith)))
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [N, sub_sub_cancel] using
      Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
  filter_upwards [fifth_real_room hl hu, fifth_seven_stability hl hu hM,
    fifth_seven_stability hl hu hN] with n hroom hlow hhigh
  intro h60 h7
  obtain ⟨hn, hlt, hroom⟩ := hroom
  obtain ⟨hl₁, hu₁⟩ := hroom _ (Or.inl rfl)
  obtain ⟨hl₂, hu₂⟩ := hroom (N n) (Or.inr rfl)
  have he := (fifth_seven_finite h60 h7 hl₂ (by omega) hn (hhigh h60 h7)).2
  rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at he
  exact ⟨(fifth_seven_finite h60 h7 hl₁ (by omega) hn (hlow h60 h7)).1, he⟩

end Erdos361.Reciprocal
