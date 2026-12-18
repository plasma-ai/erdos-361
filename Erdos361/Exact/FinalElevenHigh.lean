module

public import Erdos361.Exact.FinalElevenHighTail
import Erdos361.Exact.FinalSevenEqual
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Rows.Row6.W33Donor
import Erdos361.UpperBound.Rows.Row24.SixfoldEvenHole
import Erdos361.UpperBound.Rows.Row24.SixfoldHeavy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The first switch from 17/140 through 17/133

The sixfold interval limits the donor step and bounds the tail. At step
one the sevenfold interval ends at the target, forcing the first band and
a reflected gap from three sevenths to the switch.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row24

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Include the left endpoint of the reflected gap by the site bound. -/
private theorem reflected_gap (hP : StandingProfile U S P a)
    {L : ℕ → ℕ} {H : ℕ → ℝ} {l r u t : ℝ}
    (hL : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 l))
    (hH : Tendsto (fun n => H n / n) U (𝓝 r))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, L n ≤ z → (z : ℝ) ≤ H n → z ∈ S n)
    (hu : 0 ≤ u) (hut : u ≤ t) (hlo : 1 - r ≤ u) (hhi : t < 1 - l) : P t = P u := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_)
    (profile_monotone hP.toIsProfile hut)
  rcases le_total t (u + δ) with h | h
  · linarith [profile_sub_le hP.toIsProfile hut]
  have hg := profile_le_of_reflected_interval hP hL hH hfill (by linarith) h (by linarith) hhi
  linarith [profile_sub_le hP.toIsProfile (show u ≤ u + δ by linarith)]

/-- The light donor has step one. Its span equals its mass. -/
private theorem high_donor (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133) (hs : s = 61 / 140) (hm : P s = 3 / 28) :
    P (1 / 7) = 1 / 7 - a ∧ P (3 / 7) = 3 / 28 := by
  obtain ⟨hfloor, htop⟩ := final_eleven_high_windows hP hd ha ha' hs hm
  obtain ⟨q, ε, v, G⟩ := final_eleven_gates hs ha ha'
  have hlight := final_eleven_high_tail hP hd ha hs hm G
  have hm₀ : 1 / 7 - a - sixfoldTailCap a s q v ≤ P q := by linarith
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
  -- The sixfold block excludes one class from the entire tail.
  have htail := profile_mul_sub_le_of_reflected_class hP hd₁ (c := 0) (r₀ := (6 : ℕ) * ρ)
    (hL 6) (hH 6) (by simpa only [sub_zero] using hres 6 hd₆) (hblock 6 (by decide))
    (by linarith [G.cutoff_gt]) G.cutoff_le hright (by linarith [G.left])
  have h₆ := hcap 6 (by decide) hd₆ (hleft.trans G.blockSixLeft)
  norm_num only [r, Nat.cast_ofNat] at h₆
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · -- The empty tail leaves enough mass to force equality at the sevenfold endpoint.
    norm_num only [Nat.cast_one, one_mul] at hspan htail hw'
    have h₇ := hcap 7 (by decide) (by decide) (by
      norm_num only [l, Nat.cast_ofNat]
      linarith only [G.stepOneLeft, hbq, hw'])
    norm_num only [r, Nat.cast_ofNat, Nat.cast_one] at h₇
    have hb : b = 1 / 7 := by linarith
    have hp : P q = 1 / 7 - a := by linarith
    have hfull (h : ℕ) (hh : 2 ≤ h) :
        ∀ᶠ n in U, ∀ z : ℕ, L h n ≤ z → (z : ℝ) ≤ H h n → z ∈ S n :=
      (hblock h hh).mono fun _ hn z => hn z (Subsingleton.elim _ _)
    have h₁ := reflected_gap hP (hL 6) (hH 6) (hfull 6 (by decide)) (by norm_num : (0 : ℝ) ≤ 1 / 7)
      (by linarith : 1 / 7 ≤ q) (by norm_num only [r, Nat.cast_one, Nat.cast_ofNat]; linarith)
      (by linarith [G.left, G.cutoff_le])
    have h₃ := reflected_gap hP (hL 4) (hH 4) (hfull 4 (by decide)) (by norm_num : (0 : ℝ) ≤ 3 / 7)
      (by linarith : 3 / 7 ≤ s) (by norm_num only [r, Nat.cast_one, Nat.cast_ofNat]; linarith)
      (by norm_num only [l, Nat.cast_one, Nat.cast_ofNat]; linarith)
    exact ⟨h₁.symm.trans hp, h₃.symm.trans hm⟩
  · -- At step two the reflected double leaves a hole in the last window.
    norm_num only [Nat.cast_ofNat] at h₆ hspan htail
    have hhole := sixfold_even_hole_le hP hd (by linarith) (by linarith) G.toSixfoldDonorGates
      hbq hspan (by linarith) hy
      (by simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using hγ)
      (hmem.mono fun _ hn => hn.1) (hfill 2 (by decide))
    linarith only [G.even_lt, hfloor, htop, htail, hm, h₆, hhole]
  · -- At step three the sixfold block would contain the target.
    norm_num only [Nat.cast_ofNat] at h₆ hspan
    linarith only [G.triple, hm₀, hspan, h₆]

/-- At the first switch the short prefix is full up to one seventh. -/
theorem final_eleven_high_prefix (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133) (hm : P (61 / 140) = 3 / 28) :
    P (1 / 7) = 1 / 7 - a :=
  (high_donor hP hd ha ha' rfl hm).1

/-- The fourfold interval of the donor reflects across the first switch. -/
theorem final_eleven_high_plateau (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133) (hm : P (61 / 140) = 3 / 28) :
    P (3 / 7) = 3 / 28 :=
  (high_donor hP hd ha ha' rfl hm).2

/-- Equality at the first switch forces the full first band of order seven. -/
theorem final_eleven_high (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133) (hm : P (61 / 140) = 3 / 28) :
    a = 1 / 8 ∧ P (1 / 7) - P (1 / 8) = 1 / 56 :=
  final_seven_equal_of_prefix hP hd ha ha' (final_eleven_high_plateau hP hd ha ha' hm)
    (final_eleven_high_prefix hP hd ha ha' hm)

end Erdos361.Reciprocal
