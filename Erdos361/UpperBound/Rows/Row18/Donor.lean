module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row18.ThreeWindows
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Row 18: the donor above the quarter

On multiples of 210 with
`s ∈ [5/12, 4/9]` and a least positive member of scale `11s/40 ≤ a ≤ E = (9s - 2)/14`, suppose
`P(s) > s/4`. Write `z₀, z₁` for the windows of length `a` through `s` and `s - a`, and
`p = P(s - 2a)` for the donor, the prefix through `s - 2a`, of span `w = b - a ≤ s - 3a`. The
mixed caps (`Row18.mixedCaps_le`) give `p > r = s/3 - a`, so the donor's step and Lev parameter
are `(1, 1)`, `(1, 2)` or `(2, 1)`.

- **The doubled top** (`twoTop_short`). A cutoff `s - 2a < v ≤ s` with `2s + v ≤ 1 + a` and an
  excess `Δ` of the triple `(s, s, v)` over `a` saturate it with index `e ≥ 8` and short support
  rank `q`, `3q ≤ e + 1`. The top window carries at most `(e + 1 - q)/2` labels and the donor
  lies in `q` labels, the nonzero ones above the purity height `1 - 2s - v + 2a + eΔ`.
- **Type `(2, 1)`** (`twoOne_false`). Below `a = (4s - 1)/6` the sixfold interval holds the
  target. Above it the twofold interval leaves no member in
  `I = (1/2 - a - 2p, 1/2 - b + 2p) ⊆ [s - a, s]`, which is symmetric about `(1 - a - b)/2`.
  The top window's reflection in `n - max D` then leaves `2z₀ ≤ a - (4p - w)`, so
  `P(s) ≤ 3a/4 + w/4 ≤ s/4`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row18

open Shared

/-- **The doubled top with a short slot.** On multiples of 210, at a scale `a > 0`, let
`s - 2a < v ≤ s`, `3a ≤ s` and `2s + v ≤ 1 + a`. If the triple `(s, s, v)` exceeds `a` by
`Δ > 0`, there are an index `e ≥ 8` and a rank `1 ≤ q` with `3q ≤ e + 1` such that
`2 e Z_a(s) ≤ (e + 1 - q) a` and
`e P(s - 2a) ≤ (s - 3a) + (q - 1) max(0, s - 2a - (1 - 2s - v + 2a + eΔ))`. -/
theorem twoTop_short {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s v : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (ha : 0 < a) (hvs : v ≤ s)
    (h3a : 3 * a ≤ s) (hsv : s - 2 * a < v) (hbud : 2 * s + v ≤ 1 + a)
    (hΔ : a < 2 * (P s - P (s - a)) + (P v - P (v - a))) :
    ∃ e q : ℕ, (8 : ℝ) ≤ e ∧ (1 : ℝ) ≤ q ∧ 3 * (q : ℝ) ≤ e + 1 ∧
      2 * e * (P s - P (s - a)) ≤ (e + 1 - q) * a ∧
      e * P (s - 2 * a) ≤ (s - 3 * a) + (q - 1) * max 0 (s - 2 * a - (1 - (2 * s + v) + 2 * a +
        e * (2 * (P s - P (s - a)) + (P v - P (v - a)) - a))) := by
  classical
  set Δ := 2 * (P s - P (s - a)) + (P v - P (v - a)) - a with hΔdef
  have hΔ0 : 0 < Δ := by linarith
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set tv : Fin 3 → ℝ := ![s, s, v] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + a := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [htv] <;> linarith
  have htvsum : ∑ i, tv i = 2 * s + v := by
    simp [htv, Fin.sum_univ_three]
    ring
  obtain ⟨T, -, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hx hone (by linarith) (fun i => (htv0 i).1) (by rw [htvsum]; linarith)
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, hed, he4⟩, ⟨hA0, hAcard, -, hnestA⟩, ⟨-, hZA⟩, -,
      hpure⟩ :=
    T3.saturatedTriple 210 U S P a _ a Δ tv T hP h210 hx hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three, hΔdef, windowMass]
        ring) hΔ0
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) htv0)
  have he : (0 : ℝ) < e := by linarith
  rw [htvsum] at hpure
  -- The two top supports agree, and the short one has rank `q` with `3q ≤ e + 1`.
  have hA01 : A 0 = A 1 := (hnestA 0 1 (by simp [htv])).antisymm (hnestA 1 0 (by simp [htv]))
  have hA20 : A 2 ⊆ A 0 := hnestA 2 0 (by simp [htv]; linarith)
  have hcard : 2 * (A 0).card + (A 2).card = e + 1 := by
    rw [Fin.sum_univ_three, ← hA01] at hAcard
    omega
  have hq3 : 3 * ((A 2).card : ℝ) ≤ e + 1 := by
    have := Finset.card_le_card hA20
    exact_mod_cast (by omega : 3 * (A 2).card ≤ e + 1)
  have hq1 : (1 : ℝ) ≤ (A 2).card := by exact_mod_cast Finset.card_pos.mpr ⟨0, hA0 2⟩
  -- Every label of the donor is in the short support.
  have hT2 := hTlim 2
  simp [htv] at hT2
  have hs2 : 0 ≤ s - 2 * a := by linarith
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊(s - 2 * a) * n⌋₊ → (z : ZMod e) ∈ A 2 := by
    filter_upwards [hev, hT2.eventually (lt_mem_nhds hsv), hl (eventually_gt_atTop 0)]
      with n hn hTn hn0
    obtain ⟨hey, -, hrow, -⟩ := hn
    intro z hz hzτ
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hzT : z ≤ T 2 n := by
      have h₁ : (z : ℝ) ≤ (s - 2 * a) * n :=
        (Nat.cast_le.mpr hzτ).trans (Nat.floor_le (mul_nonneg hs2 hn'.le))
      have h₂ : (s - 2 * a) * n < T 2 n := by rwa [lt_div_iff₀ hn'] at hTn
      exact_mod_cast (h₁.trans h₂.le)
    rw [← hrow 2, ← ZMod.cast_natCast hey z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  have hF := mul_profile_le_of_pure hP hs2 (by linarith) (hA0 2) hθ hlab hpure
  rw [max_eq_right (show (0 : ℝ) ≤ s - 2 * a - a by linarith)] at hF
  refine ⟨e, (A 2).card, he8, hq1, hq3, ?_, by linarith⟩
  -- The top window carries at most `|A₀| = (e + 1 - q)/2` labels.
  have hz0 := hZA 0
  simp only [htv, Matrix.cons_val_zero, windowMass] at hz0
  rw [le_div_iff₀ he] at hz0
  have hcR : (2 * (A 0).card + (A 2).card : ℝ) * a = (e + 1) * a := by
    rw [show (2 * (A 0).card + (A 2).card : ℝ) = e + 1 by exact_mod_cast hcard]
  linarith

/-- **The donor of step two**. On multiples of 210 with `s ∈ [5/12, 4/9]`, a scale
`11s/40 ≤ a ≤ (9s - 2)/14` and `P(s) > s/4` under the mixed caps, a donor of span
`b - a ≥ 2P(s - 2a)`, top members `y n` of scale `b ≤ s - 2a`, step two and Lev parameter one
is impossible. -/
theorem twoOne_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}
    {ρ : ZMod 2} {y : ℕ → ℕ} (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n)
    (hlo : 5 / 12 ≤ s) (hhi : s ≤ 4 / 9) (hR : s / 4 < P s) (has : 11 * s / 40 ≤ a)
    (haE : a ≤ (9 * s - 2) / 14)
    (hV : 2 * (P s - P (s - a)) + P (s - 2 * a) ≤ a)
    (hU : (P s - P (s - a)) + 2 * (P (s - a) - P (s - 2 * a)) ≤ a)
    (hbc : b ≤ s - 2 * a) (hwLo : 2 * P (s - 2 * a) ≤ b - a)
    (hy : ∀ᶠ n in U, y n ∈ S n) (hyLim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hfill : ∀ k : ℕ, 2 ≤ k → ∀ lo hi : ℝ, k * a + 2 * (b - a) - 4 * P (s - 2 * a) < lo →
      hi < k * a + (k - 2) * (b - a) + 4 * P (s - 2 * a) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 2) = k * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n) :
    False := by
  have ha : 0 < a := by linarith
  have h3 : P (s - 2 * a - a) = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ (by linarith)
  have hp : s / 3 - a < P (s - 2 * a) := by linarith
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
  rcases le_or_gt a ((4 * s - 1) / 6) with hA | hA
  · -- The sixfold interval holds the target.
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
  linarith

end Erdos361.Row18
