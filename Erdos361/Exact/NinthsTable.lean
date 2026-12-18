module

public import Erdos361.Exact.CentralTable
public import Erdos361.Exact.NinthsReduction
import Erdos361.Exact.OrderFiveAll
import Erdos361.Exact.SevenRampExact
import Mathlib.Tactic.Linarith

/-! # The central table from four ninths to one half -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Below eleven twenty-fourths the order-seven ramp handles the
multiples of thirty outside the multiples of 210. The interval
already applies throughout this range on multiples of 4620. -/
theorem ninths_central {s : ℝ} (hl : 4 / 9 ≤ s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, (¬ 210 ∣ n ∨ 4620 ∣ n) →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = centralCounts s n := by
  rcases le_or_gt (11 / 24) s with hs | hs
  · exact (central_closed hs hu).mono fun _ h _ => h
  filter_upwards [order_five_all (by linarith) hu, seven_ramp_real (by linarith) hs,
    ninths_real hl hs.le] with n h5 h7 h9
  intro hn
  by_cases hd : 30 ∣ n
  · by_cases h : 7 ∣ n
    · obtain ⟨h₁, h₂⟩ := h9 (by omega)
      simp [centralCounts, hd, h, h₁, h₂]
    · obtain ⟨h₁, h₂⟩ := h7 hd h
      simp [centralCounts, hd, hs, h, h₁, h₂]
  · simp only [centralCounts, ite_eq_left hd, h5 hd]

/-- The classification at four ninths suffices to extend the same
table to all remaining target classes. -/
theorem ninths_central_of_profile (hc : NinthsProfile) {s : ℝ} (hl : 4 / 9 ≤ s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = centralCounts s n := by
  rcases le_or_gt (11 / 24) s with hs | hs
  · exact central_closed hs hu
  filter_upwards [ninths_central hl hu, ninths_real_of_profile hc hl hs.le] with n h h9
  by_cases hd : 210 ∣ n
  · obtain ⟨h₁, h₂⟩ := h9 hd
    simp [centralCounts, show 30 ∣ n by omega, show 7 ∣ n by omega, h₁, h₂]
  · exact h (Or.inl hd)

end Erdos361.Reciprocal
