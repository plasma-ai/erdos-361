module

public import Erdos361.Exact.TenSideMidData
public import Erdos361.Certificates.Row26Left.TransitionSix
public import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Rows.Row26.LeftHighSix
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The three sixfold layers at the order-ten transition

Clip each layer to the actual cutoff. Each allowance is at least
one label, so a unit charge for the discarded length still fits
the original layer bound.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row26 A1 Certificates.Row26Left

private noncomputable def clippedMass (P : ℝ → ℝ) (e : ℕ) (s t : ℝ) : ℝ :=
  P (min s t) * e + (t - min s t)

private theorem clipped_layer {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s l m : ℝ} {e k : ℕ} [NeZero e] {b : ZMod e} {F : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ᶠ n : ℕ in U, ∀ x : ℕ, (x : ZMod e) ∈ F → (1 - m) * n ≤ x → x ∈ S n)
    (hl : 0 ≤ l) (hlm : l ≤ m) (hm : m ≤ 1) (hk : k ≤ F.card) (hke : k < e) :
    clippedMass P e s m - clippedMass P e s l ≤ ((e - k : ℕ) : ℝ) * (m - l) := by
  have htail' : ∀ᶠ n : ℕ in U, ∀ x : ℕ, (x : ZMod e) ∈ F → (1 - min s m) * n ≤ x → x ∈ S n := by
    filter_upwards [htail] with n hn x hx h
    exact hn x hx ((mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_right s m) 1) (Nat.cast_nonneg n)).trans h)
  have hpart := layer_le_of_tail hP hb htail' (le_min hs hl) (min_le_min le_rfl hlm)
    ((min_le_right s m).trans hm) hk
  have hspan : 0 ≤ m - l - (min s m - min s l) := by
    rcases le_total s l with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hlm)]
      linarith only [hlm]
    · rw [min_eq_right h]
      linarith only [min_le_right s m]
  have hcount : (1 : ℝ) ≤ ((e - k : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ e - k by omega)
  unfold clippedMass
  linarith only [hpart, mul_le_mul_of_nonneg_right hcount hspan]

/-- Exclusion in the regular case with the most deficient label removed. -/
theorem ten_side_mid_six_layers {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} {T : ℕ → ℕ} {e : ℕ} [NeZero e] {b w : ZMod e} {B : Finset (ZMod e)}
    (H : TenSideMidRamp U S P a s) (hr : s ≤ 7 / 23)
    (hcard : 6 * B.card ≤ e + 3) (ha : 623 / 10000 ≤ a) (hbudget : 6 * t ≤ 1 + a)
    (hviol : 167 / 1000 * a < windowMass P a t)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hB : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧ e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = B ∧
        ∀ r ∈ B, windowHoles (S n) (leastPositive (S n)) e (T n) r ≤
          windowHoles (S n) (leastPositive (S n)) e (T n) w)
    (hw : w ∈ B) (hgrow : ∀ k ≤ 6, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1))
    (hδ₀ : 0 ≤ transitionDeficit e B.card) (hδ₁ : transitionDeficit e B.card ≤ 1 / 2)
    (h23 : e = 23 → B.card = 4)
    (hcert : transitionSixScore e B.card ≤ (e : ℚ) * (3 / 55)) :
    False := by
  have hP := H.hP
  have hs₀ : 0 ≤ s := by linarith only [H.hl]
  let g5 : ℝ := (transitionTopFive e B.card : ℚ)
  let g6 : ℝ := (transitionTopSix e B.card : ℚ)
  let δ : ℝ := (transitionDeficit e B.card : ℚ)
  let D : ℝ := (B.card : ℝ) * a - e * windowMass P a t
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hdval : δ = (B.card : ℝ) - 167 / 1000 * e := by
    dsimp [δ, transitionDeficit]
    push_cast
    ring
  have hδ₀' : 0 ≤ δ := by dsimp [δ]; exact_mod_cast hδ₀
  have hδ₁' : δ ≤ 1 / 2 := by
    simpa only [δ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hδ₁
  have hs : D < δ * a := by
    have h := mul_lt_mul_of_pos_left hviol he'
    dsimp [D]
    rw [hdval]
    nlinarith only [h]
  have ha₀ : 0 < a := by linarith
  have hhalf : 2 * D < a := by
    have h := mul_le_mul_of_nonneg_right hδ₁' ha₀.le
    linarith
  have h55 : g5 = min (7 / 23) (1 - (5 * ((1 + 623 / 10000) / 6 - 623 / 10000) +
      4 * δ * (623 / 10000))) := by
    simp only [g5, transitionTopFive, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_div, Rat.cast_one, δ]
  have h66 : g6 = min g5 (1 - (6 * ((1 + 623 / 10000) / 6 - 623 / 10000) +
      (if e = 23 then 6 else 5) * δ * (623 / 10000))) := by
    by_cases h : e = 23 <;>
      simp [g6, g5, transitionTopSix, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, h, δ]
  have hg5 : g5 ≤ (7 / 23 : ℝ) := by rw [h55]; exact min_le_left _ _
  have hg6 : g6 ≤ g5 := by rw [h66]; exact min_le_left _ _
  have hg5lo : (623 / 10000 : ℝ) ≤ g5 := by rw [h55]; exact le_min (by norm_num) (by linarith)
  have hg6lo : (623 / 10000 : ℝ) ≤ g6 := by
    rw [h66]
    refine le_min hg5lo ?_
    split <;> linarith
  have hf5 : 5 * (t - a) + 4 * D < 1 - g5 := by
    have hcap : g5 ≤ 1 - (5 * ((1 + 623 / 10000) / 6 - 623 / 10000) +
        4 * δ * (623 / 10000)) := by
      rw [h55]
      exact min_le_right _ _
    have hslope : (5 : ℝ) / 6 - 5 + 4 * δ ≤ 0 := by linarith
    nlinarith only [hs, hbudget, hcap, mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr ha)]
  have hf6 : 6 * (t - a) + (if e = 23 then 6 else 5) * D < 1 - g6 := by
    have hcap : g6 ≤ 1 - (6 * ((1 + 623 / 10000) / 6 - 623 / 10000) +
        (if e = 23 then 6 else 5) * δ * (623 / 10000)) := by
      rw [h66]
      exact min_le_right _ _
    by_cases h : e = 23
    · simp only [h, ite_true] at hcap ⊢
      have hslope : (6 : ℝ) / 6 - 6 + 6 * δ ≤ 0 := by linarith
      nlinarith only [hs, hbudget, hcap, mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr ha)]
    · simp only [h, ite_false] at hcap ⊢
      have hslope : (6 : ℝ) / 6 - 6 + 5 * δ ≤ 0 := by linarith
      nlinarith only [hs, hbudget, hcap, mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr ha)]
  have hw5 : 5 • w ∈ 5 • B := Finset.nsmul_mem_nsmul hw
  have hw6 : 6 • w ∈ 6 • B := Finset.nsmul_mem_nsmul hw
  have h5 := hgrow 5 (by decide) (by decide)
  have h6 := hgrow 6 (by decide) (by decide)
  have hl5 := clipped_layer (k := 5 * (B.card - 1)) (l := g6) (m := g5) hP hs₀ hb
    (worst_tail he hP.le_atTop hw hT hP.scale hz hB hhalf (h := 5) (by decide)
      (by change 5 * (t - a) + (5 - 1 : ℝ) * D < _; linarith))
    (by linarith) hg6 (by linarith) (by rw [Finset.card_erase_of_mem hw5]; omega) (by omega)
  have hl6 : clippedMass P e s g6 - clippedMass P e s (623 / 10000) ≤
      ((e - transitionSixExcluded e B.card : ℕ) : ℝ) * (g6 - 623 / 10000) := by
    by_cases he23 : e = 23
    · have hd : δ = (159 / 1000 : ℝ) := by rw [hdval, h23 he23, he23]; norm_num
      have hB' := hB.mono fun _ h =>
        And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.1))
      have htail := pair_tail he hP.le_atTop hT hP.scale hz hB' (m := 3) (q := 0) (H₀ := 1 - g6)
        (by change a < 2 * (3 : ℝ) * (a - 2 * D); rw [hd] at hs; linarith)
        (by simp only [he23, ite_true] at hf6; change 6 * (t - a + D) < _; linarith)
      exact clipped_layer hP hs₀ hb htail (by norm_num) hg6lo (by linarith)
        (by simp only [transitionSixExcluded, he23, ite_true]; change 6 * (B.card - 1) + 1 ≤ (6 • B).card; omega)
        (by unfold transitionSixExcluded; split <;> omega)
    · exact clipped_layer hP hs₀ hb
        (worst_tail he hP.le_atTop hw hT hP.scale hz hB hhalf (h := 6) (by decide)
          (by simp only [he23, ite_false] at hf6; change 6 * (t - a) + (6 - 1 : ℝ) * D < _; linarith))
        (by norm_num) hg6lo (by linarith)
        (by rw [Finset.card_erase_of_mem hw6]; simp only [transitionSixExcluded, he23, ite_false, add_zero]; omega)
        (by unfold transitionSixExcluded; split <;> omega)
  have hu := clipped_layer (k := 0) (l := g5) (m := 7 / 23) (F := ∅) hP hs₀ hb
    (by simp) (by linarith) hg5 (by norm_num) (by omega) he
  rw [Nat.sub_zero] at hu
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (623 / 10000) ha
  have hcert' := (Rat.cast_le (K := ℝ)).mpr hcert
  simp only [transitionSixScore, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
    Rat.cast_ofNat, Rat.cast_natCast] at hcert'
  change ((e - transitionSixExcluded e B.card : ℕ) : ℝ) * (g6 - 623 / 10000) +
    ((e - 5 * (B.card - 1) : ℕ) : ℝ) * (g5 - g6) + (e : ℝ) * (7 / 23 - g5) ≤
    (e : ℝ) * (3 / 55) at hcert'
  have hsum : clippedMass P e s (7 / 23) - clippedMass P e s (623 / 10000) ≤ e * (3 / 55 : ℝ) := by
    linarith only [hl5, hl6, hu, hcert']
  unfold clippedMass at hsum
  rw [min_eq_left hr, min_eq_right (by linarith only [H.hl] : 623 / 10000 ≤ s), hzero] at hsum
  have hm : 3 / 55 ≤ P s := by linarith only [H.hm, H.hl]
  have hsR : s = 7 / 23 := by linarith only [hr, hsum, mul_le_mul_of_nonneg_right hm he'.le]
  have hm' : 3 / 55 < P s := by linarith only [H.hm, hsR]
  linarith only [hsR, hsum, mul_lt_mul_of_pos_right hm' he']

end Erdos361.Reciprocal
