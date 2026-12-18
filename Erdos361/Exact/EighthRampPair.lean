module

public import Erdos361.Exact.EighthRampPairSource
import Erdos361.Exact.EighthRampIntegral
import Erdos361.Exact.EighthRampPrimeReceiver
import Erdos361.Exact.EighthRampRanks
import all Erdos361.UpperBound.Rows.Row22.RampCap
import Mathlib.Tactic.Linarith

/-! # The pair bound at equality on the order-eleven ramp above three eighths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- The prime receiver and the two rank estimates exclude every
remaining saturated pair, including at both endpoints. -/
theorem eighth_ramp_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s)
    {C lo : ℝ} {y : ℕ → ℕ} {Y : ℝ}
    (hcell : (C, lo) ∈ T7.rampCells ∨ C = 5 / 12 ∧ lo = 0) (ha : lo ≤ a)
    (hy : IsActualPeriod U S y Y) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbudget : 2 * (u + v) ≤ 1 + Y) (htail : u + v - 3 * Y / 2 ≤ C) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  apply le_of_not_gt
  intro hgt
  obtain ⟨e, b, T, H, θ, hodd, he, hb₀, hT₀, hT, hbT, hsH, hHC, hθ, hb, htail'⟩ :=
    eighth_ramp_pair_source D hcell hy hu hv hbudget htail hgt
  rcases he with hprime | he
  · exact eighth_ramp_prime_receiver D hsH (hHC.trans_le (Row22.cell_bounds hcell).1)
      hprime hb₀ hT₀ hT hbT hθ hb htail'
  have ht {z : ℝ} (hz : H ≤ z) (c : ZMod e) (hc : c ∈ T) : LabelTail U S e c z := by
    apply labelTail_of_error D.hP.le_atTop hθ
    filter_upwards [htail'] with n hn x hx hbound
    exact hn x (by rwa [hx]) ((add_le_add (mul_le_mul_of_nonneg_right hz
      (Nat.cast_nonneg n)) le_rfl).trans hbound.le)
  rcases le_or_gt e 199 with h | h
  · exact eighth_ramp_ranks D hcell ha hodd he h hb₀ hT₀ hT hb (by linarith [D.hl])
      hHC (ht le_rfl)
  have h201 : 201 ≤ e := by have := Nat.odd_iff.mp hodd; omega
  exact eighth_ramp_integral D hcell ha hodd h201 hb hT₀ hT (ht hHC.le)

end Erdos361.Reciprocal
