module

public import Erdos361.UpperBound.Rows.Row24.SixfoldHeavy
import Erdos361.UpperBound.Rows.Row24.SixfoldWindows
import Erdos361.UpperBound.Rows.Row6.W33
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: step one in the sixfold region

Reflecting the filled sixfold block empties the donor tail. With all
the short-prefix mass in the donor, the sevenfold block meets the target.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

/-- A light-tail donor at step one contradicts omission. -/
theorem sixfold_step_one_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s q ε v b : ℝ} {y γ : ℕ → ℕ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (G : SixfoldDonorGates a s q ε v) (hfloor : sixfoldDonorFloor a s < P (s - 2 * a))
    (hlight : P (s - 2 * a) - P q ≤ sixfoldTailCap a s q v) (hbq : b ≤ q)
    (hspan₀ : P q ≤ b - a) (hspan₁ : 3 * (b - a) + 3 * P q ≤ a + 3 * ε)
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hγ : Tendsto (fun n => (γ n : ℝ) / n) U (𝓝 (2 * (b - a) - 2 * P q)))
    (hfill : ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ,
      h * leastPositive (S n) + γ n ≤ z → (z : ℝ) ≤ ((h * y n : ℕ) : ℝ) - γ n → z ∈ S n) :
    False := by
  have hp : sixfoldDonorFloor a s - sixfoldTailCap a s q v < P q := by
    linarith only [hfloor, hlight]
  have hspan : b - a ≤ a / 3 + ε - P q := by linarith only [hspan₁]
  have hw : b - a < 2 * P q := by linarith only [hspan, G.freiman, hp]
  let L (h n : ℕ) := h * leastPositive (S n) + γ n
  let H (h n : ℕ) : ℝ := ((h * y n : ℕ) : ℝ) - γ n
  have hL (h : ℕ) : Tendsto (fun n => (L h n : ℝ) / n) U
      (𝓝 (h * a + (2 * (b - a) - 2 * P q))) := by
    refine ((hP.scale.const_mul (h : ℝ)).add hγ).congr fun n => ?_
    simp only [L, Nat.cast_add, Nat.cast_mul]
    ring
  have hH (h : ℕ) : Tendsto (fun n => H h n / n) U
      (𝓝 (h * b - (2 * (b - a) - 2 * P q))) := by
    refine ((hy.const_mul (h : ℝ)).sub hγ).congr fun n => ?_
    simp only [H, Nat.cast_mul]
    ring
  have htail : P (s - 2 * a) ≤ P q := by
    rcases G.stepOneTail with hq | ⟨hlo, hhi⟩
    · rw [hq]
    · exact profile_le_of_reflected_interval hP (hL 6) (hH 6) (hfill 6 (by norm_num))
        (by linarith only [ha, G.cutoff_gt]) G.cutoff_le
        (by norm_num only [Nat.cast_ofNat]; linarith only [hhi, hp, hspan₀])
        (by norm_num only [Nat.cast_ofNat]; linarith only [hlo, hspan, hw, hp])
  have hp₀ : sixfoldDonorFloor a s < P q := hfloor.trans_le htail
  have hleft : 7 * a + (2 * (b - a) - 2 * P q) < 1 := by
    linarith only [hw, hbq, G.stepOneLeft]
  have hright : 1 < 7 * b - (2 * (b - a) - 2 * P q) := by
    linarith only [hspan₀, hp₀, G.stepOneRight]
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hleft' := Row6.eventually_lt_of_scaled hP.le_atTop (hL 7) hone hleft
  have hright' := Row6.eventually_lt_of_scaled hP.le_atTop hone (hH 7) hright
  have hbad : ∀ᶠ n in (U : Filter ℕ), False := by
    filter_upwards [hP.omits, hleft', hright', hfill 7 (by norm_num)] with n hnot hlo hhi hmem
    exact hnot (hmem n (by exact_mod_cast hlo.le) hhi.le)
  exact hbad.exists.elim fun _ h => h

/-- Excess in the sixfold region forces a light donor of step two, three or four. -/
theorem exists_sixfold_donor_ge_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 2468 / 5575)
    (ha₀ : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (ha₁ : a ≤ 17 / 133)
    (hex : (5 * s - 1) / 11 < P s) :
    ∃ q ε v : ℝ, SixfoldDonorGates a s q ε v ∧
      P (s - 2 * a) - P q ≤ sixfoldTailCap a s q v ∧
      ∃ (y γ : ℕ → ℕ) (b : ℝ) (d : ℕ) (ρ : ZMod d), 2 ≤ d ∧ d ≤ 4 ∧ a ≤ b ∧ b ≤ q ∧
        d * P q ≤ b - a ∧ 3 * (b - a) + 3 * d * P q ≤ d * (a + 3 * ε) ∧
        Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
        Tendsto (fun n => ((d * γ n : ℕ) : ℝ) / n) U (𝓝 (2 * (b - a) - 2 * d * P q)) ∧
        (∀ᶠ n in U, y n ∈ S n ∧ (leastPositive (S n) : ZMod d) = ρ) ∧
        ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ →
          h * leastPositive (S n) + d * γ n ≤ z → z + d * γ n ≤ h * y n → z ∈ S n := by
  have ha : 0 < a := by linarith only [hs₀, ha₀]
  have hfloor := (sixfold_windows_of_excess hP h420 hs₀ hs₁ ha₀ ha₁ hex).1
  obtain ⟨q, ε, v, G⟩ := sixfold_donor_choices hs₀ hs₁ ha₀ ha₁
  have hlight := sixfold_tail_le_of_excess hP h420 hs₀ hs₁ ha₀ G hex
  obtain ⟨y, γ, b, d, ρ, hd₀, hd₁, hab, hbq, hspan₀, hspan₁, hy, hγ, hmem, hfill⟩ :=
    sixfold_light_donor hP h420 ha G hfloor hlight
  have hd₂ : 2 ≤ d := by
    by_contra hd
    have hd' : d = 1 := by omega
    subst d
    refine sixfold_step_one_false (γ := γ) hP ha G hfloor hlight hbq
      (by simpa only [Nat.cast_one, one_mul] using hspan₀)
      (by simpa only [Nat.cast_one, mul_one, one_mul] using hspan₁)
      hy (by simpa only [Nat.cast_one, Nat.one_mul, mul_one] using hγ) ?_
    intro h hh
    filter_upwards [hfill h hh] with n hn z hlo hhi
    have hz : ((z + γ n : ℕ) : ℝ) ≤ ((h * y n : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      linarith only [hhi]
    exact hn z (Subsingleton.elim _ _) (by simpa only [Nat.one_mul] using hlo)
      (by simpa only [Nat.one_mul] using (Nat.cast_le.mp hz))
  exact ⟨q, ε, v, G, hlight, y, γ, b, d, ρ, hd₂, hd₁, hab, hbq, hspan₀, hspan₁, hy, hγ, hmem, hfill⟩

end Erdos361.Row24
