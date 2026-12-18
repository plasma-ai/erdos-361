module

public import Erdos361.Exact.FinalSixfoldTail
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Rows.Row6.W33Donor
import Erdos361.UpperBound.Rows.Row24.SixfoldEvenHole
import Erdos361.UpperBound.Rows.Row24.SixfoldHeavy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strictness in the sixfold region

At step two the omission bound shortens the donor span. This puts the
reflected sixfold interval across the whole tail, so the tail contributes
at most half its length. Step one would put the target inside the
sevenfold interval.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row24

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The upper bound is strict on the sixfold region above the first switch. -/
theorem final_sixfold_lt (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (hs : 61 / 140 < s) (hs' : s ≤ 2468 / 5575)
    (ha : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (ha' : a ≤ 17 / 133) :
    P s < (5 * s - 1) / 11 := by
  by_contra! hm
  obtain ⟨hfloor, htop⟩ := final_sixfold_windows hP hd hs hs' ha ha' hm
  obtain ⟨q, ε, v, G⟩ := final_sixfold_gates hs hs' ha ha'
  have hlight := final_sixfold_tail hP hd hs ha hm G
  have hm₀ : sixfoldDonorFloor a s - sixfoldTailCap a s q v ≤ P q := by linarith
  have hw : q - a < 4 * P q := by linarith [G.width]
  have hm₁ : 0 < P q := by linarith [G.cutoff_gt]
  have hf : a + 3 * ε < 9 * P q := by linarith [G.loss_lt]
  obtain ⟨y, γ, b, d, ρ, hd₁, hd₄, hab, hbq, hspan, hspan', hy, hγ, hmem, hfill⟩ :=
    Row6.sixfoldDonorWithLoss hP hd (by linarith) G.cutoff_gt G.budget G.loss_nonneg G.loss
      (by linarith) hf (by linarith)
  -- Step four exceeds the width, so every remaining step divides six.
  have hd₃ : d ≤ 3 := by
    by_contra h
    obtain rfl : d = 4 := by omega
    norm_num only [Nat.cast_ofNat] at hspan
    linarith
  have hd₆ : d ∣ 6 := by
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl <;> decide
  have hscale : (1 : ℝ) ≤ d := by exact_mod_cast hd₁
  have hw' : b - a < 2 * d * P q := by
    linarith only [hspan', mul_lt_mul_of_pos_left hf (show (0 : ℝ) < d by linarith)]
  let L (h n : ℕ) := h * leastPositive (S n) + d * γ n
  let H (h n : ℕ) : ℝ := ((h * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ)
  let l (h : ℕ) := h * a + (2 * (b - a) - 2 * d * P q)
  let r (h : ℕ) := h * b - (2 * (b - a) - 2 * d * P q)
  have hL (h : ℕ) : Tendsto (fun n => (L h n : ℝ) / n) U (𝓝 (l h)) := by
    refine ((hP.scale.const_mul (h : ℝ)).add hγ).congr fun n => ?_
    simp only [L, Nat.cast_add, Nat.cast_mul]
    ring
  have hH (h : ℕ) : Tendsto (fun n => H h n / n) U (𝓝 (r h)) := by
    refine ((hy.const_mul (h : ℝ)).sub hγ).congr fun n => ?_
    simp only [H, Nat.cast_mul]
    ring
  have hblock (h : ℕ) (hh : 2 ≤ h) : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ →
      L h n ≤ z → (z : ℝ) ≤ H h n → z ∈ S n := by
    filter_upwards [hfill h hh] with n hn z hz hlo hhi
    have hz' : ((z + d * γ n : ℕ) : ℝ) ≤ ((h * y n : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      dsimp only [H] at hhi
      linarith only [hhi]
    exact hn z hz hlo (by exact_mod_cast hz')
  have hres (h : ℕ) (hh : d ∣ h) : ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ := by
    filter_upwards [hd] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d).mpr ((hd₆.trans (by decide : 6 ∣ 420)).trans hn),
      (ZMod.natCast_eq_zero_iff h d).mpr hh, zero_mul]
  have hcap (h : ℕ) (hh : 2 ≤ h) (hh' : d ∣ h) (hlo : l h < 1) : r h ≤ 1 :=
    (one_le_or_le_one_of_block hP (hres h hh') (hL h) (hH h)
      ((hblock h hh).mono fun _ hn z hz h₁ h₂ => hn z hz (by exact_mod_cast h₁) h₂)).resolve_left
      (not_le.mpr hlo)
  have hleft : l 6 < 6 * a + (q - a) := by
    norm_num only [l, Nat.cast_ofNat]
    linarith only [hw', hbq]
  have hright : 1 - r 6 < q := by
    norm_num only [r, Nat.cast_ofNat]
    linarith only [G.right, hm₀, hspan, mul_le_mul_of_nonneg_right hscale hm₁.le]
  have h₆ := hcap 6 (by decide) hd₆ (hleft.trans G.blockSixLeft)
  norm_num only [r, Nat.cast_ofNat] at h₆
  -- Reflection excludes one class from the whole tail if the left endpoint fits.
  have htail (hle : s - 2 * a < 1 - l 6) :=
    profile_mul_sub_le_of_reflected_class hP hd₁ (c := 0) (r₀ := (6 : ℕ) * ρ)
      (hL 6) (hH 6) (by simpa only [sub_zero] using hres 6 hd₆) (hblock 6 (by decide))
      (by linarith [G.cutoff_gt]) G.cutoff_le hright hle
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · -- At step one the entire tail is empty.
    norm_num only [Nat.cast_one, one_mul] at hspan hw' hspan'
    have ht := htail (by
      norm_num only [l, Nat.cast_one, Nat.cast_ofNat]
      linarith only [G.left, hm₀, hspan', hw'])
    norm_num only [Nat.cast_one, one_mul] at ht
    have h₇ := hcap 7 (by decide) (by decide) (by
      norm_num only [l, Nat.cast_ofNat]
      linarith only [G.stepOneLeft, hbq, hw'])
    norm_num only [r, Nat.cast_ofNat, Nat.cast_one] at h₇
    unfold sixfoldDonorFloor at hfloor
    linarith only [hs, ht, hfloor, hspan, h₇]
  · -- The upper endpoint bound at six controls the lower endpoint as well.
    norm_num only [Nat.cast_ofNat] at h₆ hspan
    have ht := htail (by
      norm_num only [l, Nat.cast_ofNat]
      linarith only [G.even_left, hm₀, h₆])
    norm_num only [Nat.cast_ofNat] at ht
    have hhole := sixfold_even_hole_le hP hd (by linarith) (by linarith) G.toSixfoldDonorGates
      hbq hspan (by linarith) hy
      (by simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using hγ)
      (hmem.mono fun _ hn => hn.1) (hfill 2 (by decide))
    linarith only [G.even_lt, hfloor, htop, ht, hm, h₆, hhole]
  · -- At step three the sixfold block would contain the target.
    norm_num only [Nat.cast_ofNat] at h₆ hspan
    linarith only [G.triple, hm₀, hspan, h₆]

end Erdos361.Reciprocal
