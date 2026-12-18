module

public import Erdos361.UpperBound.Rows.Row24.SixfoldStepOne
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Rows.Row24.SixfoldWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: steps three and four in the sixfold region

For step three the sixfold block hits the target. For step four the
donor either exceeds its packing width or the reflected block removes
one tail class.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

private theorem sixfold_step_three_four_false
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s q ε v b : ℝ} {y γ : ℕ → ℕ} {d : ℕ} {ρ : ZMod d}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    (G : SixfoldDonorGates a s q ε v) (hfloor : sixfoldDonorFloor a s < P (s - 2 * a))
    (hlight : P (s - 2 * a) - P q ≤ sixfoldTailCap a s q v) (hbq : b ≤ q)
    (hd : d = 3 ∨ d = 4) (hspan₀ : d * P q ≤ b - a)
    (hspan₁ : 3 * (b - a) + 3 * d * P q ≤ d * (a + 3 * ε))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hγ : Tendsto (fun n => ((d * γ n : ℕ) : ℝ) / n) U (𝓝 (2 * (b - a) - 2 * d * P q)))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = (6 : ℕ) * ρ →
      6 * leastPositive (S n) + d * γ n ≤ z → z + d * γ n ≤ 6 * y n → z ∈ S n) :
    False := by
  have hp : sixfoldDonorFloor a s - sixfoldTailCap a s q v < P q := by
    linarith only [hfloor, hlight]
  have hspan : b - a ≤ d * (a / 3 + ε - P q) := by nlinarith only [hspan₁]
  have hd₀ : 0 < d := by rcases hd with rfl | rfl <;> decide
  have hw : b - a < 2 * d * P q := by
    have hlt : a / 3 + ε - P q < 2 * P q := by linarith only [G.freiman, hp]
    have h := mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hd₀ : (0 : ℝ) < d)
    nlinarith only [hspan, h]
  let L (n : ℕ) := 6 * leastPositive (S n) + d * γ n
  let H (n : ℕ) : ℝ := ((6 * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ)
  let ℓ := 6 * a + (2 * (b - a) - 2 * d * P q)
  let r := 6 * b - (2 * (b - a) - 2 * d * P q)
  have hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 ℓ) := by
    refine ((hP.scale.const_mul 6).add hγ).congr fun n => ?_
    simp only [L, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hH : Tendsto (fun n => H n / n) U (𝓝 r) := by
    refine ((hy.const_mul 6).sub hγ).congr fun n => ?_
    simp only [H, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hblock : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = (6 : ℕ) * ρ →
      L n ≤ z → (z : ℝ) ≤ H n → z ∈ S n := by
    filter_upwards [hfill] with n hn z hz hlo hhi
    have hz' : ((z + d * γ n : ℕ) : ℝ) ≤ ((6 * y n : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      dsimp only [H] at hhi
      linarith only [hhi]
    exact hn z hz hlo (by exact_mod_cast hz')
  have hleft : ℓ < 6 * a + (q - a) := by dsimp only [ℓ]; linarith only [hw, hbq]
  have hq : 0 ≤ q := by linarith only [ha, G.cutoff_gt]
  rcases hd with rfl | rfl
  · have hres : ∀ᶠ n : ℕ in U, (n : ZMod 3) = (6 : ℕ) * ρ := h420.mono fun n hn => by
      rw [(ZMod.natCast_eq_zero_iff n 3).mpr ((by decide : 3 ∣ 420).trans hn),
        (ZMod.natCast_eq_zero_iff 6 3).mpr (by decide), zero_mul]
    have hrealBlock : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 3) = (6 : ℕ) * ρ →
        (L n : ℝ) ≤ z → (z : ℝ) ≤ H n → z ∈ S n :=
      hblock.mono fun _ hn z hz hlo hhi => hn z hz (by exact_mod_cast hlo) hhi
    have hr : r ≤ 1 := (one_le_or_le_one_of_block hP hres hL hH hrealBlock).resolve_left
      (not_le.mpr (hleft.trans G.blockSixLeft))
    have hright : 6 * a + 18 * P q ≤ r := by
      dsimp only [r]
      norm_num only [Nat.cast_ofNat] at hspan₀ ⊢
      linarith only [hspan₀]
    linarith only [hr, hright, G.stepThree, hp]
  · norm_num only [Nat.cast_ofNat] at hspan₀
    rcases G.stepFour with h | ⟨hfloor₄, hlo, hhi⟩
    · linarith only [hbq, hspan₀, h, hp]
    · have hres : ∀ᶠ n : ℕ in U, (n : ZMod 4) - -((6 : ℕ) * ρ) = (6 : ℕ) * ρ :=
        h420.mono fun n hn => by
          rw [(ZMod.natCast_eq_zero_iff n 4).mpr ((by decide : 4 ∣ 420).trans hn), zero_sub, neg_neg]
      have hright : 6 * a + 24 * P q ≤ r := by
        dsimp only [r]
        norm_num only [Nat.cast_ofNat]
        linarith only [hspan₀]
      have hleft₄ : ℓ < 6 * a + 2 * (q - a) - 8 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) := by
        dsimp only [ℓ]
        norm_num only [Nat.cast_ofNat]
        linarith only [hbq, hp]
      have htail := profile_mul_sub_le_of_reflected_class hP (d := 4) (by decide)
        hL hH hres hblock hq G.cutoff_le
        (by linarith only [hhi, hright, hp]) (by linarith only [hlo, hleft₄])
      norm_num only [Nat.cast_ofNat] at htail
      linarith only [htail, hfloor, hfloor₄, hspan₀, hbq]

/-- Only step two remains for a sixfold donor under excess. -/
theorem exists_sixfold_donor_step_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 2468 / 5575)
    (ha₀ : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (ha₁ : a ≤ 17 / 133)
    (hex : (5 * s - 1) / 11 < P s) :
    ∃ q ε v : ℝ, SixfoldDonorGates a s q ε v ∧
      P (s - 2 * a) - P q ≤ sixfoldTailCap a s q v ∧
      ∃ (y γ : ℕ → ℕ) (b : ℝ) (ρ : ZMod 2), a ≤ b ∧ b ≤ q ∧
        2 * P q ≤ b - a ∧ 3 * (b - a) + 6 * P q ≤ 2 * (a + 3 * ε) ∧
        Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
        Tendsto (fun n => ((2 * γ n : ℕ) : ℝ) / n) U (𝓝 (2 * (b - a) - 4 * P q)) ∧
        (∀ᶠ n in U, y n ∈ S n ∧ (leastPositive (S n) : ZMod 2) = ρ) ∧
        ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 2) = h * ρ →
          h * leastPositive (S n) + 2 * γ n ≤ z → z + 2 * γ n ≤ h * y n → z ∈ S n := by
  obtain ⟨q, ε, v, G, hlight, y, γ, b, d, ρ, hd₂, hd₄, hab, hbq, hspan₀, hspan₁, hy, hγ, hmem, hfill⟩ :=
    exists_sixfold_donor_ge_two hP h420 hs₀ hs₁ ha₀ ha₁ hex
  have hfloor := (sixfold_windows_of_excess hP h420 hs₀ hs₁ ha₀ ha₁ hex).1
  have hd : d = 2 := by
    by_contra hne
    exact sixfold_step_three_four_false hP h420 (by linarith only [hs₀, ha₀])
      G hfloor hlight hbq (by omega) hspan₀ hspan₁ hy hγ (hfill 6 (by norm_num))
  subst d
  refine ⟨q, ε, v, G, hlight, y, γ, b, ρ, hab, hbq, ?_, ?_, hy, ?_, hmem, hfill⟩
  · norm_num only [Nat.cast_ofNat] at hspan₀
    exact hspan₀
  · norm_num only [Nat.cast_ofNat] at hspan₁
    linarith only [hspan₁]
  · simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using hγ

end Erdos361.Row24
