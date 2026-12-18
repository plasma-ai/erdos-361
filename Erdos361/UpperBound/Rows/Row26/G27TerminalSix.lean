module

public import Erdos361.UpperBound.Rows.Row26.G27TerminalNine

import Erdos361.Certificates.A15Powers.Data
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row26.G27TerminalSixEleven
import Erdos361.UpperBound.Rows.Row26.LeftHighSix
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The sixth-power caps on the G27 terminal strips

The regular ranks use the fifth and sixth tails from the least-element windows, each with
the most deficient label removed. Order 23 uses the full sixth tail. From order 100 the
fifth tail alone bounds the 4620 prefix. The small orders use complete power supports. -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.G27

open Shared A1 A15 Row26 Certificates Certificates.T5bSevenfold

private def sharpMin : ℚ := 594 / 9269

private def sharpDeficit (e j : ℕ) : ℚ := (j : ℚ) - (e : ℚ) / 6

private def sixTopFive (c l δ : ℚ) : ℚ :=
  min c (1 - (5 * ((1 + l) / 6 - l) + 4 * δ * l))

private def sixTopSix (c l δ : ℚ) (full : Bool) : ℚ :=
  min (sixTopFive c l δ) (1 - (6 * ((1 + l) / 6 - l) + (if full then 6 else 5) * δ * l))

private def sixCount (j : ℕ) (full : Bool) : ℕ := 6 * (j - 1) + if full then 1 else 0

private def sixScore (c l δ : ℚ) (e j : ℕ) (full : Bool) : ℚ :=
  ((e - sixCount j full : ℕ) : ℚ) * (sixTopSix c l δ full - l) +
    ((e - 5 * (j - 1) : ℕ) : ℚ) * (sixTopFive c l δ - sixTopSix c l δ full) +
    (e : ℚ) * (c - sixTopFive c l δ)

private def sharpSixScore (e j : ℕ) : ℚ :=
  sixScore (11 / 36) sharpMin (sharpDeficit e j) e j (e == 23)

private theorem sharpSix_checked :
    ∀ (e : Fin 100) (j : Fin 18), 0 < e.val → ¬ e.val ∣ 4620 →
      e.val < 6 * j.val → 6 * j.val ≤ e.val + (if e.val % 2 = 0 then 2 else 3) →
      e.val ∈ [9, 16, 17] ∨ sharpSixScore e.val j.val ≤ (e.val : ℚ) * (33 / 598) := by
  decide +kernel

private def sharpSixteenSpec : Spec :=
  ⟨4620, 1, 6, NQ.ofFrac 594 9269, NQ.ofFrac 327 5000, NQ.ofFrac 11 36, NQ.ofFrac 5327 30000,
    NQ.ofFrac 33 598, []⟩

private def sharpSixteenCases : List (ℕ × ℕ × List ℕ × List A15Powers.Choice) :=
  A15Powers.sixRows.map fun row => (16, 8, [0, row.1.1, row.1.2], row.2)

private theorem sharpSixteen_ok : sharpSixteenSpec.exactOK sharpSixteenCases 16 3 = true := by
  decide +kernel

private theorem sharpSixteen_seventh :
    ∀ b r v : ZMod 16, b.val % 4 = 0 → b ∉ 6 • ({0, r, v} : Finset (ZMod 16)) →
      b ∉ 7 • ({0, r, v} : Finset (ZMod 16)) := by decide +kernel

private theorem sixteen_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {G : Spec} {a t : ℝ} {T : ℕ → ℕ} {b : ZMod 16} {B : Finset (ZMod 16)}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, G.modulus ∣ n) (hD₄ : 4 ∣ G.modulus)
    (ha : 0 < a) (ha₀ : (G.low.val : ℝ) ≤ a) (ha₁ : a ≤ G.cap.val)
    (ht : t ≤ G.cap.val) (hviol : (G.rateNum / G.rateDen : ℝ) * a < windowMass P a t)
    (hden : 0 < G.rateDen) (hord : G.ordinary 16 3 = true) (hrank : G.rateNum * 16 < G.rateDen * 3)
    (hok : G.exactOK sharpSixteenCases 16 3 = true) (hlo : (G.low.val : ℝ) ≤ G.cutoff.val)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 16) = b)
    (hfix : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ 16 ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 16) = B)
    (hB₀ : 0 ∈ B) (hj : B.card = 3) (hmiss : b ∉ 6 • B) : P G.cutoff.val ≤ G.bench.val := by
  have hdiv : b.val % 4 = 0 := by
    obtain ⟨n, hbn, hn⟩ := (hb.and hD).exists
    rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 16)]
    exact Nat.mod_eq_zero_of_dvd (hD₄.trans hn)
  obtain ⟨x, y, z, -, -, -, hsupport⟩ := Finset.card_eq_three.mp hj
  have hzero : 0 = x ∨ 0 = y ∨ 0 = z := by
    simpa only [hsupport, Finset.mem_insert, Finset.mem_singleton] using hB₀
  have hmiss' : b ∉ 7 • B := by
    rcases hzero with rfl | rfl | rfl
    · rw [hsupport] at hmiss ⊢
      exact sharpSixteen_seventh b y z hdiv hmiss
    · rw [hsupport] at hmiss ⊢
      have hh : ({x, 0, z} : Finset (ZMod 16)) = {0, x, z} := by
        ext r
        simp [or_comm, or_assoc]
      rw [hh] at hmiss ⊢
      exact sharpSixteen_seventh b x z hdiv hmiss
    · rw [hsupport] at hmiss ⊢
      have hh : ({x, y, 0} : Finset (ZMod 16)) = {0, x, y} := by
        ext r
        simp [or_comm, or_assoc]
      rw [hh] at hmiss ⊢
      exact sharpSixteen_seventh b x y hdiv hmiss
  have htail : T5b.SevenTails U S G 16 B := by
    intro h hh r hr
    exact T5b.sevenfold_profile_tail (G := G) (b := 0) (by norm_num)
      (leastPositive_actualPeriod hP ha) hP.le_atTop hT hz hfix hden
      (by rwa [hj]) (by rwa [hj]) hviol ht ha₀ ha₁ hh hr
  exact T5b.exact_profile_le (G := G) (cases := sharpSixteenCases) hP (by norm_num) hB₀
    (by simpa only [sumFinset_const] using hmiss') hb hD (by rwa [hj]) (fun _ => htail) ha₀ hlo

private theorem six_layers {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} {c l δ : ℚ} {full : Bool} {T : ℕ → ℕ} {e : ℕ} [NeZero e] {b w : ZMod e} {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (ha : 0 < a) (hl : (0 : ℝ) ≤ l) (ha₀ : (l : ℝ) ≤ a)
    (hc₀ : l ≤ c) (hc₁ : c ≤ 1) (hbudget : 6 * t ≤ 1 + a)
    (hs : (B.card : ℝ) * a - e * windowMass P a t < (δ : ℝ) * a)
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
    (hδ₁ : δ ≤ 1 / 2) (hfull : full = true → δ ≤ 5 / 12) :
    P (c : ℝ) * e ≤ (sixScore c l δ e B.card full : ℝ) := by
  let g₅ : ℝ := (sixTopFive c l δ : ℝ)
  let g₆ : ℝ := (sixTopSix c l δ full : ℝ)
  let D : ℝ := (B.card : ℝ) * a - e * windowMass P a t
  change D < (δ : ℝ) * a at hs
  have he := NeZero.pos e
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hc : (c : ℝ) ≤ 1 := by exact_mod_cast hc₁
  have hδ₁' : (δ : ℝ) ≤ 1 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hδ₁
  have hhalf : 2 * D < a := by
    linarith [mul_le_mul_of_nonneg_right hδ₁' ha.le]
  have h₅ : g₅ = min (c : ℝ) (1 - (5 * ((1 + l) / 6 - l) + 4 * (δ : ℝ) * l)) := by
    simp only [g₅, sixTopFive, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_div, Rat.cast_one]
  have h₆ : g₆ = min g₅ (1 - (6 * ((1 + l) / 6 - l) + (if full then 6 else 5) * (δ : ℝ) * l)) := by
    cases full <;> simp [g₆, g₅, sixTopSix, Rat.cast_min, Rat.cast_sub, Rat.cast_mul]
  have hg₅ : g₅ ≤ (c : ℝ) := by rw [h₅]; exact min_le_left _ _
  have hg₆ : g₆ ≤ g₅ := by rw [h₆]; exact min_le_left _ _
  have hg₅lo : (l : ℝ) ≤ g₅ := by
    rw [h₅]
    have hδl := mul_le_mul_of_nonneg_right hδ₁' hl
    exact le_min (by exact_mod_cast hc₀) (by linarith)
  have hg₆lo : (l : ℝ) ≤ g₆ := by
    rw [h₆]
    refine le_min hg₅lo ?_
    have hδl := mul_le_mul_of_nonneg_right hδ₁' hl
    split <;> linarith
  have hf₅ : 5 * (t - a) + 4 * D < 1 - g₅ := by
    have hcap : g₅ ≤ 1 - (5 * ((1 + l) / 6 - l) + 4 * (δ : ℝ) * l) := by
      rw [h₅]
      exact min_le_right _ _
    have hslope : (5 : ℝ) / 6 - 5 + 4 * (δ : ℝ) ≤ 0 := by linarith
    nlinarith only [hs, hbudget, hcap, mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr ha₀)]
  have hf₆ : 6 * (t - a) + (if full then 6 else 5) * D < 1 - g₆ := by
    have hcap : g₆ ≤ 1 - (6 * ((1 + l) / 6 - l) + (if full then 6 else 5) * (δ : ℝ) * l) := by
      rw [h₆]
      exact min_le_right _ _
    by_cases h : full = true
    · simp only [h, ite_true] at hcap ⊢
      have hslope : (6 : ℝ) / 6 - 6 + 6 * (δ : ℝ) ≤ 0 := by linarith
      nlinarith only [hs, hbudget, hcap, mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr ha₀)]
    · have hfalse := Bool.eq_false_iff.mpr h
      simp [hfalse] at hcap ⊢
      have hslope : (6 : ℝ) / 6 - 6 + 5 * (δ : ℝ) ≤ 0 := by linarith
      nlinarith only [hs, hbudget, hcap, mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr ha₀)]
  have hw₅ : 5 • w ∈ 5 • B := Finset.nsmul_mem_nsmul hw
  have hw₆ : 6 • w ∈ 6 • B := Finset.nsmul_mem_nsmul hw
  have h5 := hgrow 5 (by decide) (by decide)
  have h6 := hgrow 6 (by decide) (by decide)
  have hlayer₅ := layer_le_of_tail (k := 5 * (B.card - 1)) (l := g₆) (m := g₅) hP hb
    (worst_tail he hP.le_atTop hw hT hP.scale hz hB hhalf (h := 5) (by decide)
      (by change 5 * (t - a) + (5 - 1 : ℝ) * D < _; linarith))
    (hl.trans hg₆lo) hg₆ (hg₅.trans hc) (by rw [Finset.card_erase_of_mem hw₅]; omega)
  have hlayer₆ : (P g₆ - P (l : ℝ)) * e ≤
      ((e - sixCount B.card full : ℕ) : ℝ) * (g₆ - l) := by
    by_cases hf : full = true
    · have hd : (δ : ℝ) ≤ 5 / 12 := by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (hfull hf)
      have hB' := hB.mono fun _ h =>
        And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 h.2.2.2.1))
      have ht := pair_tail he hP.le_atTop hT hP.scale hz hB' (m := 3) (q := 0) (H₀ := 1 - g₆)
        (by change a < 2 * (3 : ℝ) * (a - 2 * D); linarith [mul_le_mul_of_nonneg_right hd ha.le])
        (by simp only [hf, ite_true] at hf₆; change 6 * (t - a + D) < _; linarith)
      refine layer_le_of_tail (k := sixCount B.card full) hP hb ht hl hg₆lo (hg₆.trans (hg₅.trans hc)) ?_
      simp [sixCount, hf]
      have hpos : 0 < (6 • B).card := Finset.card_pos.mpr ⟨6 • w, hw₆⟩
      omega
    · have hfalse := Bool.eq_false_iff.mpr hf
      refine layer_le_of_tail (k := sixCount B.card full) hP hb
        (worst_tail he hP.le_atTop hw hT hP.scale hz hB hhalf (h := 6) (by decide) ?_)
        hl hg₆lo (hg₆.trans (hg₅.trans hc)) ?_
      · have htail : 6 * (t - a) + 5 * D < 1 - g₆ := by simpa [hfalse] using hf₆
        change 6 * (t - a) + (6 - 1 : ℝ) * D < _
        linarith only [htail]
      · rw [Finset.card_erase_of_mem hw₆]
        simp [sixCount, hfalse]
        omega
  have hu := mul_le_mul_of_nonneg_right (profile_sub_le hP.toIsProfile hg₅) he'.le
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale (l : ℝ) ha₀
  simp only [sixScore, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]
  change P (c : ℝ) * e ≤ ((e - sixCount B.card full : ℕ) : ℝ) * (g₆ - l) +
    ((e - 5 * (B.card - 1) : ℕ) : ℝ) * (g₅ - g₆) + (e : ℝ) * ((c : ℝ) - g₅)
  rw [hzero, sub_zero] at hlayer₆
  nlinarith only [hlayer₅, hlayer₆, hu]

private theorem sharp_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} {T : ℕ → ℕ} {e : ℕ} [NeZero e] {b w : ZMod e} {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (ha₀ : (sharpMin : ℝ) ≤ a) (hbudget : 6 * t ≤ 1 + a)
    (hviol : a / 6 < windowMass P a t) (he₁ : 100 ≤ e) (hj : e < 6 * B.card)
    (hδ : sharpDeficit e B.card ≤ 1 / 2)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hB : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧ e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = B ∧
      ∀ r ∈ B, windowHoles (S n) (leastPositive (S n)) e (T n) r ≤
        windowHoles (S n) (leastPositive (S n)) e (T n) w)
    (hw : w ∈ B) (hgrow : 5 * B.card ≤ (5 • B).card + 4) : P (11 / 36) ≤ 33 / 598 := by
  let l : ℝ := (sharpMin : ℝ)
  let u : ℝ := 1 / 6 + 13 * l / 6
  have hl : l = 594 / 9269 := by norm_num [l, sharpMin]
  have hlpos : 0 < l := by rw [hl]; norm_num
  have hlu : l ≤ u := by norm_num [u, hl]
  have hu : u ≤ (11 / 36 : ℝ) := by norm_num [u, hl]
  have he := NeZero.pos e
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have he₁' : (100 : ℝ) ≤ e := by exact_mod_cast he₁
  have hj' : (e : ℝ) < 6 * B.card := by exact_mod_cast hj
  have ha : 0 < a := hlpos.trans_le ha₀
  have hδ' : (B.card : ℝ) - (e : ℝ) / 6 ≤ 1 / 2 := by
    have hR : ((sharpDeficit e B.card : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hδ
    simpa [sharpDeficit] using hR
  let D : ℝ := (B.card : ℝ) * a - e * windowMass P a t
  have hhalf : 2 * D < a := by
    have hs := mul_lt_mul_of_pos_left hviol he'
    have hm := mul_le_mul_of_nonneg_right hδ' ha.le
    dsimp [D]
    nlinarith only [hs, hm]
  have htu : 5 * (t - a) + 4 * D < 1 - u := by dsimp [u]; linarith
  have ht := worst_tail he hP.le_atTop hw hT hP.scale hz hB hhalf (h := 5) (H₀ := 1 - u) (by decide)
    (by change 5 * (t - a) + (5 - 1 : ℝ) * D < _; linarith)
  have hw₅ : 5 • w ∈ 5 • B := Finset.nsmul_mem_nsmul hw
  have hcard : 5 * (B.card - 1) ≤ ((5 • B).erase (5 • w)).card := by
    rw [Finset.card_erase_of_mem hw₅]
    omega
  have hbound := layer_le_of_tail hP hb ht hlpos.le hlu (by linarith) hcard
  have hsub : 5 * (B.card - 1) ≤ e := by
    have h := Finset.card_le_univ ((5 • B).erase (5 • w))
    rw [ZMod.card] at h
    omega
  have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨w, hw⟩
  have hr : ((e - 5 * (B.card - 1) : ℕ) : ℝ) ≤ (e : ℝ) / 6 + 5 := by
    rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have h₁ := hbound.trans (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hlu))
  have h₂ := mul_le_mul_of_nonneg_right (profile_sub_le hP.toIsProfile hu) he'.le
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale l ha₀
  refine le_of_mul_le_mul_right ?_ he'
  simp only [hzero, sub_zero] at h₁
  norm_num [u, hl] at h₁ h₂
  nlinarith only [h₁, h₂, he₁']

private theorem six_seventeen_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} {T : ℕ → ℕ} {b : ZMod 17} {B : Finset (ZMod 17)}
    (hP : StandingProfile U S P a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 17) = b)
    (hfix : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ leastPositive (S n) ∈ S n ∧ 17 ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 17) = B)
    (hB₀ : 0 ∈ B) (hj : B.card = 3)
    (hm : a < 8 * (a - 2 * ((B.card : ℝ) * a - 17 * windowMass P a t)))
    (hH : 8 * (t - a + ((B.card : ℝ) * a - 17 * windowMass P a t)) < 1) : False := by
  have htail := pair_tail (by decide : 0 < 17) hP.le_atTop hT hP.scale hz hfix
    (m := 4) (q := 0) (H₀ := 1) (by norm_num; linarith) (by norm_num; linarith)
  have hfull : 8 • B = Finset.univ := by
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    have h := cauchyDavenportMulti 17 8 (fun _ => B) (by decide) fun _ => ⟨0, hB₀⟩
    rw [sumFinset_const] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hj, smul_eq_mul] at h
    have hc := Finset.card_le_univ (8 • B)
    rw [ZMod.card] at hc
    exact Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
  obtain ⟨n, hn, _, hnS⟩ := (htail.and (hb.and hP.omits)).exists
  exact hnS (hn n (by rw [hfull]; exact Finset.mem_univ _) (by simp))

/-- The sharp sixth-power cap in the upper 4620 terminal range. -/
theorem terminal4620_sixfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₁ : a ≤ 327 / 5000)
    (hex : Row26.bound s < P s) (hband : 36 * Row26.bound s ≤ 31 * a) :
    windowMass P a (s - 2 * a) ≤ a / 6 := by
  by_contra! hviol
  have ha₀ : (sharpMin : ℝ) ≤ a := by
    unfold Row26.bound at hband
    norm_num [sharpMin]; linarith
  have ha : 0 < a := by norm_num [sharpMin] at ha₀; linarith
  let t := s - 2 * a
  have ht₆ : 6 * t ≤ 1 + a := by
    dsimp [t]
    unfold Row26.bound at hband
    linarith
  have hv : (1 / 6 : ℝ) * a < windowMass P a t := by dsimp [t]; linarith
  obtain ⟨e, T, b, w, B, he, hed, hstrict, -, hodd, heven, hB₀, hw, hmiss, hgrow, hT, hz, hfix⟩ :=
    Row3.exists_powerIndexOn (h := 6) hP (leastPositive_actualPeriod hP ha) hD
      (by decide) (by decide) (by norm_num) (by dsimp [t]; linarith)
      (by exact_mod_cast ht₆) hv
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hj : e < 6 * B.card := by exact_mod_cast (show (e : ℝ) < 6 * B.card by linarith)
  have hrank : 6 * B.card ≤ e + if e % 2 = 0 then 2 else 3 := by
    split_ifs with he0
    · have := heven (by decide) he0
      omega
    · have := hodd (by decide) (by omega)
      omega
  have hcardR : (6 : ℚ) * B.card ≤ e + 3 := by
    exact_mod_cast (show 6 * B.card ≤ e + 3 by split at hrank <;> omega)
  have hδ₁ : sharpDeficit e B.card ≤ 1 / 2 := by
    unfold sharpDeficit
    linarith
  have hb := hfix.mono fun _ hn => hn.1
  have hB := hfix.mono fun _ hn => hn.2
  have hcore := hB.mono fun _ hn =>
    And.intro hn.1 (And.intro hn.2.2.1 hn.2.2.2.1)
  have hP' : 33 / 598 < P (11 / 36) := by
    have hmono := profile_monotone hP.toIsProfile hs₁
    unfold Row26.bound at hex
    linarith
  have hv' : a / 6 < windowMass P a t := hviol
  by_cases he₁ : 100 ≤ e
  · exact hP'.not_ge (sharp_large hP ha₀ ht₆ hv' he₁ hj hδ₁ hT hz hb hB hw (hgrow 5 (by decide) (by decide)))
  have her : e < 100 := by omega
  have hjr : B.card < 18 := by split at hrank <;> omega
  rcases sharpSix_checked ⟨e, her⟩ ⟨B.card, hjr⟩ he hed hj hrank with hsmall | hregular
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
    rcases hsmall with rfl | rfl | rfl
    · norm_num at hrank
      refine sixth_omission_false (Or.inl rfl) (by omega) hB₀ hmiss ?_
      obtain ⟨n, hbn, hn⟩ := (hb.and hD).exists
      rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
      exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 4620).trans hn)
    · norm_num at hrank
      have h := sixteen_score (G := sharpSixteenSpec) hP hD (by decide) ha
        (by simpa [sharpSixteenSpec, sharpMin, NQ.val_ofFrac] using ha₀)
        (by norm_num [sharpSixteenSpec, NQ.val_ofFrac]; linarith)
        (by norm_num [sharpSixteenSpec, NQ.val_ofFrac]; linarith)
        (by norm_num [sharpSixteenSpec]; linarith) (by decide) (by decide) (by decide)
        sharpSixteen_ok (by norm_num [sharpSixteenSpec, NQ.val_ofFrac])
        hT hz hb hcore hB₀ (by omega) hmiss
      exact hP'.not_ge (by simpa [sharpSixteenSpec, NQ.val_ofFrac] using h)
    · norm_num at hrank
      have hj₃ : B.card = 3 := by omega
      have hjR : (B.card : ℝ) = 3 := by exact_mod_cast hj₃
      have hdef : (B.card : ℝ) * a - 17 * windowMass P a t < a / 6 := by rw [hjR]; linarith
      have hfix' := hB.mono fun _ hn =>
        And.intro hn.1 (And.intro hn.2.1 (And.intro hn.2.2.1 hn.2.2.2.1))
      exact six_seventeen_false hP hT hz hb hfix' hB₀ hj₃ (by linarith)
        (by norm_num [sharpMin] at ha₀; linarith)
  · apply hP'.not_ge
    have hcast : ((sharpDeficit e B.card : ℚ) : ℝ) = (B.card : ℝ) - e / 6 := by simp [sharpDeficit]
    have hgap : (B.card : ℝ) * a - e * windowMass P a t < (sharpDeficit e B.card : ℝ) * a := by
      rw [hcast]
      nlinarith only [mul_lt_mul_of_pos_left hv' he']
    have hfull : (e == 23) = true → sharpDeficit e B.card ≤ 5 / 12 := by
      intro h
      have he23 := Nat.eq_of_beq_eq_true h
      subst e
      norm_num at hj hrank
      have hj₄ : B.card = 4 := by omega
      norm_num [sharpDeficit, hj₄]
    have h := six_layers (c := 11 / 36) (l := sharpMin) (full := e == 23) hP ha
      (by norm_num [sharpMin]) ha₀ (by norm_num [sharpMin]) (by norm_num) ht₆ hgap
      hT hz hb hB hw hgrow hδ₁ hfull
    rw [show ((11 / 36 : ℚ) : ℝ) = 11 / 36 by norm_num] at h
    have hsR : ((sharpSixScore e B.card : ℚ) : ℝ) ≤ (e : ℝ) * (33 / 598) := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hregular
    exact le_of_mul_le_mul_right (h.trans (by simpa [sharpSixScore, mul_comm] using hsR)) he'

private def row21SixRank (e : ℕ) : ℕ := (e + if e % 2 = 0 then 2 else 3) / 6

private def row21SixFull (e : ℕ) : Bool := (e == 22) || (e == 23)

private def row21SixDeficit (e j : ℕ) : ℚ := (j : ℚ) - (167 / 1000) * e

private theorem row21Six_checked : ∀ e : Fin 1500, let j := row21SixRank e.val
    0 < e.val → ¬ e.val ∣ 420 → 167 * e.val < 1000 * j →
    (row21SixFull e.val = true → row21SixDeficit e.val j ≤ 5 / 12) ∧
    (e.val ∈ [9, 11, 16, 17] ∨
      sixScore (43 / 140) (63 / 1000) (row21SixDeficit e.val j) e.val j (row21SixFull e.val) ≤
        (e.val : ℚ) * (71 / 1265)) := by
  decide +kernel

private def row21SixteenSpec : Spec :=
  ⟨420, 167, 1000, NQ.ofFrac 63 1000, NQ.ofFrac 327 5000, NQ.ofFrac 43 140,
    NQ.ofFrac 5327 30000, NQ.ofFrac 71 1265, []⟩

private theorem row21Sixteen_ok : row21SixteenSpec.exactOK sharpSixteenCases 16 3 = true := by
  decide +kernel

/-- The sixth-power cap in the upper terminal range on multiples of 420. -/
theorem terminal420_sixfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (ha₀ : 63 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hex : Row21.bound s < P s) (hbudget : 6 * s - 1 ≤ 13 * a) :
    windowMass P a (s - 2 * a) ≤ (167 / 1000) * a := by
  by_contra! hviol
  let t := s - 2 * a
  have ha : 0 < a := by linarith
  have ht : 6 * t ≤ 1 + a := by dsimp [t]; linarith
  have hv : (167 / 1000 : ℝ) * a < windowMass P a t := hviol
  obtain ⟨e, T, b, w, B, he, hed, hstrict, -, hodd, heven, hB₀, hw, hmiss, hgrow, hT, hz, hfix⟩ :=
    Row3.exists_powerIndexOn (h := 6) hP (leastPositive_actualPeriod hP ha) hD
      (by decide) (by decide) (by norm_num) (by dsimp [t]; linarith) (by exact_mod_cast ht) hv
  have : NeZero e := ⟨he.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hjN : 167 * e < 1000 * B.card := by
    exact_mod_cast (show (167 : ℝ) * e < 1000 * B.card by linarith)
  have hjlow : e < 6 * B.card := by omega
  have hrank : 6 * B.card ≤ e + if e % 2 = 0 then 2 else 3 := by
    split_ifs with he0
    · have := heven (by decide) he0
      omega
    · have := hodd (by decide) (by omega)
      omega
  have he₁ : e < 1500 := by split at hrank <;> omega
  have hj : B.card = row21SixRank e := by
    unfold row21SixRank
    split <;> simp_all <;> omega
  have hδ : row21SixDeficit e B.card ≤ 1 / 2 := by
    have hJ : (6 : ℚ) * B.card ≤ e + 3 := by
      exact_mod_cast (show 6 * B.card ≤ e + 3 by split at hrank <;> omega)
    unfold row21SixDeficit
    linarith only [hJ, Nat.cast_nonneg (α := ℚ) e]
  have hgap : (B.card : ℝ) * a - e * windowMass P a t < (row21SixDeficit e B.card : ℝ) * a := by
    simp only [row21SixDeficit, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    nlinarith only [mul_lt_mul_of_pos_left hv he']
  obtain ⟨hfull, hcases⟩ := row21Six_checked ⟨e, he₁⟩ he hed (by simpa only [← hj] using hjN)
  have hb := hfix.mono fun _ hn => hn.1
  have hB := hfix.mono fun _ hn => hn.2
  have hcore := hB.mono fun _ hn =>
    And.intro hn.1 (And.intro hn.2.2.1 hn.2.2.2.1)
  have hP' : 71 / 1265 < P (43 / 140) := by
    have hm := profile_monotone hP.toIsProfile hs₁
    unfold Row21.bound at hex
    linarith
  rcases hcases with hsmall | hreg
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmall
    rcases hsmall with rfl | rfl | rfl | rfl
    · refine sixth_omission_false (Or.inl rfl) (by simpa [row21SixRank] using hj) hB₀ hmiss ?_
      obtain ⟨n, hbn, hn⟩ := (hb.and hD).exists
      rw [← hbn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
      exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 420).trans hn)
    · exact hP'.not_ge (terminal420_sixfold_eleven hP ha₀ ha₁ ht hv hT hz hb hcore hB₀
        (by simpa [row21SixRank] using hj) hmiss)
    · have h := sixteen_score (G := row21SixteenSpec) hP hD (by decide) ha
        (by norm_num [row21SixteenSpec, NQ.val_ofFrac]; linarith)
        (by norm_num [row21SixteenSpec, NQ.val_ofFrac]; linarith)
        (by norm_num [row21SixteenSpec, NQ.val_ofFrac]; linarith)
        (by norm_num [row21SixteenSpec]; linarith) (by decide) (by decide) (by decide)
        row21Sixteen_ok (by norm_num [row21SixteenSpec, NQ.val_ofFrac])
        hT hz hb hcore hB₀ (by simpa [row21SixRank] using hj) hmiss
      exact hP'.not_ge (by simpa [row21SixteenSpec, NQ.val_ofFrac] using h)
    · have hj₃ : B.card = 3 := by simpa [row21SixRank] using hj
      have hjR : (B.card : ℝ) = 3 := by exact_mod_cast hj₃
      have hdef : (B.card : ℝ) * a - 17 * windowMass P a t < (161 / 1000 : ℝ) * a := by
        rw [hjR]
        linarith
      have hfix' := hB.mono fun _ hn =>
        And.intro hn.1 (And.intro hn.2.1 (And.intro hn.2.2.1 hn.2.2.2.1))
      exact six_seventeen_false hP hT hz hb hfix' hB₀ hj₃ (by linarith) (by linarith)
  · have h := six_layers (c := 43 / 140) (l := 63 / 1000) (full := row21SixFull e) hP ha
        (by norm_num) (by simpa only [Rat.cast_div, Rat.cast_ofNat] using ha₀) (by norm_num) (by norm_num)
        ht hgap hT hz hb hB hw hgrow hδ (by simpa only [← hj] using hfull)
    rw [show ((43 / 140 : ℚ) : ℝ) = 43 / 140 by norm_num] at h
    have hreg' : sixScore (43 / 140) (63 / 1000) (row21SixDeficit e B.card) e B.card (row21SixFull e) ≤
        (e : ℚ) * (71 / 1265) := by simpa only [← hj] using hreg
    have hsR : ((sixScore (43 / 140) (63 / 1000) (row21SixDeficit e B.card) e B.card (row21SixFull e) : ℚ) : ℝ)
        ≤ (e : ℝ) * (71 / 1265) := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hreg'
    exact hP'.not_ge (le_of_mul_le_mul_right (h.trans (by simpa only [mul_comm] using hsR)) he')

/-- The terminal comparison on multiples of 420 from its doubled window gate. -/
theorem terminal420_of_doubled {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (hdouble : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 63 / 1000 ≤ a → a ≤ 327 / 5000 →
      Row21.bound s < P s → WindowPairCapUpTo P a s) :
    ScaledPrefixBound 420 s (Row21.bound s) (63 / 1000) (327 / 5000) :=
  terminal420 hs₀ hs₁ fun U S P a hP hD ha ha' hex =>
    ⟨hdouble U S P a hP hD ha ha' hex, terminal420_sixfold hP hD hs₀ hs₁ ha ha' hex,
      terminal420_ninefold hP hD hs₀ hs₁ ha ha'⟩

/-- The complete 4620 terminal comparison, including its sharp sixth and ninth powers. -/
theorem terminal4620_bound {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) :
    ScaledPrefixBound 4620 s (Row26.bound s) (max (623 / 10000) ((9 * s - 1) / 28))
      (327 / 5000) :=
  terminal4620_of_sixfold hs₀ hs₁ fun _ _ _ _ hP hD _ ha₁ hex hband =>
    terminal4620_sixfold hP hD hs₀ hs₁ ha₁ hex hband

end Erdos361.G27
