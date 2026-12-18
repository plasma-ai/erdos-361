module

public import Erdos361.UpperBound.Anchors.A15.HighGrowthGeometry

import Erdos361.UpperBound.Outer.Kneser
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact rank reduction for the bounded third high growth quotient -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.A15

open Shared
open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-- The rounded rank at the seventh-word stabilizer quotient. -/
def growthSeventhRank (d : ℕ) : ℕ := if d = 8 ∨ d = 9 then 1 else 1 + (d - 2) / 7

private theorem rank_of_nonzero_repeat {d : ℕ} {D : Finset (ZMod d)} {b : ZMod d}
    (h₀ : 0 ∈ D) (hm : b ∉ sumFinset (fun _ : Fin 7 => D))
    (hrep : ∀ r : ZMod d, r ≠ 0 → ∃ k : Fin 8, k.val • r = b) : D.card ≤ 1 := by
  have hsub : D ⊆ {0} := by
    intro r hr
    rw [Finset.mem_singleton]
    by_contra! hn
    obtain ⟨k, hk⟩ := hrep r hn
    exact hm (hk ▸ nsmul_mem_sumFinset h₀ hr (show k.val ≤ 7 by omega))
  simpa using Finset.card_le_card hsub

/-- Applying the seventh-word stabilizer inside the actual doubled
quotient bounds its occupied input rank, including the two small powers. -/
theorem growth_rank_divisor {e n : ℕ} (he : 0 < e) (hclass : 420 ∣ n) (Q : Finset (ZMod e))
    (hQ₀ : 0 ∈ Q) (hm : (n : ZMod e) ∉ sumFinset (fun _ : Fin 7 => Q)) :
    ∃ d, d ∣ e ∧ 0 < d ∧ ¬ d ∣ 420 ∧ Q.card * d ≤ growthSeventhRank d * e := by
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨d, hd, hd₀, hpre, -, -, hword, hsize⟩ :=
    kneserZModQuotient e 7 (fun _ => Q) (by decide) (fun _ => ⟨0, hQ₀⟩)
  let D := Q.image (ZMod.cast : ZMod e → ZMod d)
  have hD₀ : 0 ∈ D := Finset.mem_image.mpr ⟨0, hQ₀, ZMod.cast_zero⟩
  have hm' := mt (hpre (n : ZMod e)).mpr hm
  rw [ZMod.cast_natCast hd] at hm'
  have hb : (n : ZMod d) ≠ 0 := by
    intro hb
    apply hm'
    rw [hb]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hD₀, by simp⟩
  have hnd : ¬ d ∣ 420 := fun hv => hb ((ZMod.natCast_eq_zero_iff n d).mpr (hv.trans hclass))
  refine ⟨d, hd, hd₀, hnd, (hsize (0 : Fin 7)).trans (Nat.mul_le_mul_right e ?_)⟩
  by_cases h8 : d = 8
  · subst d
    have hp : ∀ (b r : ZMod 8), (2 : ZMod 8) * b = 0 → b ≠ 0 → r ≠ 0 →
        ∃ k : Fin 8, k.val • r = b := by decide +kernel
    have h2 : (2 : ZMod 8) * (n : ZMod 8) = 0 := by
      have h := (ZMod.natCast_eq_zero_iff (2 * n) 8).mpr (by omega : 8 ∣ 2 * n)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
    simpa [growthSeventhRank] using rank_of_nonzero_repeat hD₀ hm' (fun r => hp _ r h2 hb)
  by_cases h9 : d = 9
  · subst d
    have hp : ∀ (b r : ZMod 9), (3 : ZMod 9) * b = 0 → b ≠ 0 → r ≠ 0 →
        ∃ k : Fin 8, k.val • r = b := by decide +kernel
    have h3 : (3 : ZMod 9) * (n : ZMod 9) = 0 := by
      have h := (ZMod.natCast_eq_zero_iff (3 * n) 9).mpr (by omega : 9 ∣ 3 * n)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
    simpa [growthSeventhRank] using rank_of_nonzero_repeat hD₀ hm' (fun r => hp _ r h3 hb)
  have hr := hword (n : ZMod e) hm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  unfold growthSeventhRank
  rw [ite_eq_right (not_or.mpr ⟨h8, h9⟩)]
  omega

private def rate (e j : ℕ) : ℚ := min (1 / 4) (1 / 2 - (2 * (j : ℚ) - 1) / e)

private def score (e j : ℕ) (a : ℚ) : ℚ :=
  a / 2 + a * rate e j + (921 / 3080 - 4 * a) * (j : ℚ) / e

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ranks_checked : ∀ (e j d : Fin 25), 0 < d.val → ¬ d.val ∣ 420 → d.val ∣ e.val →
    j.val * d.val ≤ growthSeventhRank d.val * e.val →
    ((e.val = 11 ∨ e.val = 13) ∧ j.val = 2) ∨
      (score e.val j.val (1223 / 23100) ≤ 3 / 56 ∧ score e.val j.val (921 / 15400) ≤ 3 / 56) := by
  decide +kernel

/-- The exact bounded rank envelope leaves only ranks two at orders eleven
and thirteen. -/
theorem third_growth_rank_cases {e j d : ℕ} (he₀ : 0 < e) (he : e < 25) (hj : j ≤ e)
    (hd₀ : 0 < d) (hd : d ∣ e) (hd' : ¬ d ∣ 420) (hjd : j * d ≤ growthSeventhRank d * e)
    {a v y m : ℝ} (hal : 1223 / 23100 ≤ a) (har : a ≤ 921 / 15400)
    (hv : v ≤ a / 4) (hg : v + y ≤ a / 2) (hr : (2 * (j : ℝ) - 1) * a ≤ y * e)
    (hm : m ≤ a / 2 + v + (921 / 3080 - 4 * a) * j / e) :
    ((e = 11 ∨ e = 13) ∧ j = 2) ∨ m ≤ 3 / 56 := by
  rcases ranks_checked ⟨e, he⟩ ⟨j, hj.trans_lt he⟩ ⟨d, (Nat.le_of_dvd he₀ hd).trans_lt he⟩
    hd₀ hd' hd hjd with h | ⟨hleft, hright⟩
  · exact Or.inl h
  right
  have he' : (0 : ℝ) < e := by exact_mod_cast he₀
  have ha : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1223 / 23100).trans hal
  have hyv := (div_le_iff₀ he').mpr hr
  let r : ℝ := min (1 / 4) (1 / 2 - (2 * (j : ℝ) - 1) / e)
  have hv' : v ≤ a * r := by
    dsimp only [r]
    rw [mul_min_of_nonneg _ _ ha]
    apply le_min
    · linarith only [hv]
    · have heq : (2 * (j : ℝ) - 1) * a / e = a * ((2 * (j : ℝ) - 1) / e) := by ring
      nlinarith only [hg, hyv, heq]
  let slope : ℝ := 1 / 2 + r - 4 * (j : ℝ) / e
  let y₀ : ℝ := (921 / 3080) * (j : ℝ) / e
  have hm' : m ≤ y₀ + a * slope := by
    have heq : a / 2 + a * r + (921 / 3080 - 4 * a) * j / e = y₀ + a * slope := by
      dsimp [y₀, slope]; ring
    linarith only [hm, hv', heq]
  have hreal (z : ℚ) (hz : score e j z ≤ 3 / 56) : y₀ + (z : ℝ) * slope ≤ 3 / 56 := by
    have hz' : ((score e j z : ℚ) : ℝ) ≤ (((3 / 56 : ℚ)) : ℝ) := by exact_mod_cast hz
    norm_num [score, rate, Rat.cast_min] at hz'
    have heq : y₀ + (z : ℝ) * slope = (z : ℝ) / 2 + (z : ℝ) * r +
        (921 / 3080 - 4 * (z : ℝ)) * j / e := by dsimp [y₀, slope]; ring
    rw [heq]
    simpa only [r] using hz'
  by_cases hslope : 0 ≤ slope
  · have h := hreal (921 / 15400) hright
    norm_num at h
    linarith only [h, hm', mul_le_mul_of_nonneg_right har hslope]
  · have h := hreal (1223 / 23100) hleft
    norm_num at h
    linarith only [h, hm', mul_le_mul_of_nonpos_right hal (le_of_not_ge hslope)]

end Erdos361.A15
