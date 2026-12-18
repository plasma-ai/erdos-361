module

public import Erdos361.UpperBound.Rows.Row24.SixfoldGates
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.W33
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: the reflected hole left by the even donor

Reflect the doubled donor through `z ↦ n - 2z`. The resulting interval
lies in the last window. Its ends sum to `n - x_n - y_n`, so the
window residues and their reflected copies both miss the interval.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

/-- The even donor's doubled block and the symmetric hole bound the top window. -/
theorem sixfold_even_hole_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s q ε v b : ℝ} {y γ : ℕ → ℕ} {ρ : ZMod 2}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) (hs : a < s)
    (G : SixfoldDonorGates a s q ε v) (hbq : b ≤ q) (hspan : 2 * P q ≤ b - a)
    (hU6 : 6 * a + 4 * (b - a) + 4 * P q ≤ 1)
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hγ : Tendsto (fun n => ((2 * γ n : ℕ) : ℝ) / n) U (𝓝 (2 * (b - a) - 4 * P q)))
    (hmem : ∀ᶠ n in U, y n ∈ S n)
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = (2 : ℕ) * ρ →
      2 * leastPositive (S n) + 2 * γ n ≤ z → z + 2 * γ n ≤ 2 * y n → z ∈ S n) :
    2 * windowMass P a s ≤ b - 4 * P q := by
  have hl := hP.le_atTop
  have hone := tendsto_natCast_div_self hl
  have hzero := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hl
  let x (n : ℕ) := leastPositive (S n)
  let T (n : ℕ) : ℕ := ⌊s * n⌋₊
  have hx := leastPositive_actualPeriod hP ha
  have hxlim : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hP.scale
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) := tendsto_floor_mul_div hl (ha.le.trans hs.le)
  have hR := projectedPrefixLimit U S P x a hP.toIsProfile hx T s hT
  have hp := profile_nonneg hP.toIsProfile q
  push_cast at hγ
  have e₁ := Row6.eventually_lt_of_scaled hl hxlim hT hs
  have e₂ := Row6.eventually_lt_of_scaled hl
    (f := fun n => 2 * (T n : ℝ) + 2 * y n)
    (g := fun n => (n : ℝ) + 2 * γ n + 2 * x n)
    (((hT.const_mul 2).add (hy.const_mul 2)).congr fun n => by ring)
    (((hone.add hγ).add (hxlim.const_mul 2)).congr fun n => by ring)
    (by linarith only [hU6, hspan, G.even.holeLeft])
  have e₃ := Row6.eventually_lt_of_scaled hl
    (f := fun n => 2 * (x n : ℝ) + 2 * γ n) (g := fun n => (n : ℝ))
    (((hxlim.const_mul 2).add hγ).congr fun n => by ring) hone
    (by linarith only [hp, hbq, G.budget, G.cutoff_gt])
  have e₄ := Row6.eventually_lt_of_scaled hl
    (f := fun n => (n : ℝ)) (g := fun n => 2 * (T n : ℝ) + 2 * x n + 2 * γ n) hone
    ((((hT.const_mul 2).add (hxlim.const_mul 2)).add hγ).congr fun n => by ring)
    (by linarith only [hspan, G.even.holeRight])
  have e₅ := Row6.eventually_lt_of_scaled hl
    (f := fun n => 2 * (T n : ℝ) + y n + 1) (g := fun n => (n : ℝ) + x n)
    ((((hT.const_mul 2).add hy).add hzero).congr fun n => by ring)
    ((hone.add hxlim).congr fun n => by ring) (by linarith only [hbq, G.even.budget])
  have htwo : (2 : ℕ) * ρ = 0 := by
    rw [(ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2), zero_mul]
  have hhole : ∀ᶠ n in U, 2 * ((rowResidues (S n) (x n) (T n)).card : ℝ) + y n ≤
      2 * x n + 2 * γ n := by
    filter_upwards [e₁, e₂, e₃, e₄, e₅, hfill, hmem, hx.mem, hP.omits, h420,
      hxlim.eventually (lt_mem_nhds ha)] with n h₁ h₂ h₃ h₄ h₅ hfn hyS hxS hnS h4 hxn
    have h₁' : x n < T n := by exact_mod_cast h₁
    have h₂' : 2 * T n + 2 * y n < n + 2 * γ n + 2 * x n := by exact_mod_cast h₂
    have h₃' : 2 * x n + 2 * γ n < n := by exact_mod_cast h₃
    have h₄' : n < 2 * T n + 2 * x n + 2 * γ n := by exact_mod_cast h₄
    have h₅' : 2 * T n + y n + 1 < n + x n := by exact_mod_cast h₅
    have hev : 2 ∣ n := (by norm_num : 2 ∣ 420).trans h4
    have hn₂ : n / 2 * 2 = n := Nat.div_mul_cancel hev
    have hL : n / 2 + γ n - y n + y n = n / 2 + γ n :=
      Nat.sub_add_cancel (by omega)
    have hH : n / 2 - x n - γ n + x n + γ n = n / 2 := by
      have h : x n + γ n ≤ n / 2 := by omega
      rw [Nat.sub_sub, add_assoc, Nat.sub_add_cancel h]
    have hx₀ : 0 < x n := Nat.pos_of_ne_zero fun h => by simp [h] at hxn
    have hgap : ∀ z, n / 2 + γ n - y n ≤ z → z ≤ n / 2 - x n - γ n → z ∉ S n := by
      intro z hlo hhi hz
      have h2z : 2 * z ≤ n := by omega
      have hmem2 := hfn (n - 2 * z) (by
          rw [Nat.cast_sub h2z, (ZMod.natCast_eq_zero_iff n 2).mpr hev, htwo,
            (ZMod.natCast_eq_zero_iff (2 * z) 2).mpr (dvd_mul_right 2 z), sub_zero])
        (by change 2 * x n + 2 * γ n ≤ n - 2 * z; omega) (by omega)
      have hsum := (S n).add_mem ((S n).add_mem hz hz) hmem2
      rw [show z + z + (n - 2 * z) = n by omega] at hsum
      exact hnS hsum
    have hcount := Row6.two_mul_card_add_le_of_hole (x := x n) (T := T n)
      (L := n / 2 + γ n - y n) (H := n / 2 - x n - γ n) hnS hxS hx₀ hyS
      (by omega) (by omega) (by omega) (by omega) hgap
    have : 2 * (rowResidues (S n) (x n) (T n)).card + y n ≤ 2 * x n + 2 * γ n := by omega
    exact_mod_cast this
  have hf : Tendsto (fun n => (2 * ((rowResidues (S n) (x n) (T n)).card : ℝ) + y n) / n) U
      (𝓝 (2 * windowMass P a s + b)) := ((hR.const_mul 2).add hy).congr fun n => by ring
  have hg : Tendsto (fun n => (2 * (x n : ℝ) + 2 * γ n) / n) U
      (𝓝 (2 * a + (2 * (b - a) - 4 * P q))) :=
    ((hxlim.const_mul 2).add hγ).congr fun n => by ring
  have hz₀ := le_of_tendsto_of_tendsto hf hg
    (hhole.mono fun n hn => div_le_div_of_nonneg_right hn (Nat.cast_nonneg n))
  linarith only [hz₀]

end Erdos361.Row24
