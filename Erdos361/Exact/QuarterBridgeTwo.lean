module

public import Erdos361.Exact.QuarterBridgeMiddle
public import Erdos361.Exact.QuarterBridgeStrict
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Excluding a prefix of difference step two -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

set_option maxHeartbeats 600000 in
theorem quarter_bridge_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}
    {ρ : ZMod 2} {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n)
    (hlo : 5 / 12 ≤ s) (hhi : s < 4 / 9) (hR : P s = s / 4) (has : 11 * s / 40 ≤ a)
    (haE : a < (9 * s - 2) / 14) (haB : a < (4 - 3 * s) / 20)
    (hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a)
    (hU : (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ a)
    (hbc : b ≤ s - 2 * a) (hPb : P b = P (s - 2 * a)) (hwLo : 2 * P (s - 2 * a) ≤ b - a)
    (hy : ∀ᶠ n in U, y n ∈ S n) (hyLim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hfill : ∀ k : ℕ, 2 ≤ k → ∀ lo hi : ℝ, k * a + 2 * (b - a) - 4 * P (s - 2 * a) < lo →
      hi < k * a + (k - 2) * (b - a) + 4 * P (s - 2 * a) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 2) = k * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n) :
    False := by
  have ha : 0 < a := by linarith
  have h3 : P (s - 2 * a - a) = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ (by linarith)
  have hp : s / 3 - a ≤ P (s - 2 * a) := by linarith
  -- The targets are even, as is every class `k ρ` with `k` even.
  have hlat (k : ℕ) (hk : 2 ∣ k) :
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (n : ZMod 2) = (k : ℕ) * ρ + (2 : ℕ) * z := by
    filter_upwards [h210] with n hn
    intro z
    have h0 : (n : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff n 2).mpr ((by norm_num : 2 ∣ 210).trans hn)
    have hk0 : (k : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff k 2).mpr hk
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h0, hk0, h2]
    ring
  have h₆ : 6 * a + 4 * (b - a) + 4 * P (s - 2 * a) ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn, hnS, hnl⟩ := ((hfill 6 (by norm_num) 1 1 (by push_cast; linarith)
      (by push_cast; linarith)).and (hP.omits.and (hlat 6 (by norm_num)))).exists
    exact hnS (hn n (by simpa using hnl 0) (by simp) (by simp))
  -- The twofold interval leaves a gap `I` symmetric about `(1 - a - b)/2`.
  have hgap := T3.gap_of_fill hP (by push_cast; linarith) (hfill 2 le_rfl) (hlat 2 (dvd_refl 2))
  have hz := T3.windowMass_le_of_gap 1 hP ha hy hyLim (t := s)
    (c₁ := 1 / 2 - a - 2 * P (s - 2 * a)) (c₂ := 1 / 2 - b + 2 * P (s - 2 * a))
    (α := 1 / 2 - a - 2 * P (s - 2 * a)) (β := 1 / 2 - b + 2 * P (s - 2 * a))
    (fun lo hi h₁ h₂ => hgap lo hi (by push_cast; linarith) (by push_cast; linarith))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by push_cast; linarith)
    (by push_cast; linarith) le_rfl le_rfl (by push_cast; linarith) (by push_cast; linarith)
  simp only [windowMass] at hz
  have hb : b = s - 2 * a := by linarith
  have htop : 2 * (P s - P (s - a)) = b - 4 * P (s - 2 * a) := by linarith
  have hgap' : P (1 / 2 - b + 2 * P (s - 2 * a)) = P (1 / 2 - a - 2 * P (s - 2 * a)) :=
    T3.profile_eq_of_gap hP (by linarith) (by linarith)
      (fun lo hi hl hr => hgap lo hi (by push_cast; linarith) (by push_cast; linarith))
  have hev := h210.mono fun _ hn => (by decide : 2 ∣ 210).trans hn
  have hy' : IsActualPeriod U S y b := ⟨hy, hyLim, by linarith⟩
  have hf : QuarterBridgeFill U S (2 * b - 4 * P (s - 2 * a)) (2 * a + 4 * P (s - 2 * a)) 0 := by
    intro lo hi hl hr
    have hh := hfill 2 le_rfl lo hi (by push_cast; linarith) (by push_cast; linarith)
    rwa [show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul] at hh
  have hw := quarter_bridge_strict hP hev ha hy' hf hb (by linarith) hwLo
    (by linarith) h₆ hgap' htop
  have hg : P (1 / 2 - a) = P (1 / 2 - b) := by
    rwa [show 1 / 2 - b + 2 * P (s - 2 * a) = 1 / 2 - a by linarith,
      show 1 / 2 - a - 2 * P (s - 2 * a) = 1 / 2 - b by linarith] at hgap'
  refine quarter_bridge_middle (ρ := ρ) hP hev haE haB hy' hb (by linarith) (by linarith)
    (by linarith) hg ?_
  intro k hk lo hi hl hr
  apply hfill k hk lo hi
  · linarith
  · linarith

end Erdos361.Reciprocal
