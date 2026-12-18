module

public import Erdos361.UpperBound.Rows.Row16.G15ShiftedLabels
import Erdos361.UpperBound.Rows.Row16.G15RankLarge
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uncontracted shifted occupancies at orders at least forty-three -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Row16

open Certificates.Row16R40Envelope (occupancy kernelOK)

private theorem occupancy_le_of_terms {e k h A B : ℕ}
    (hterm : ∀ f : ℕ, 0 < f → f ≤ k → f ∣ e → ¬ (e / f) ∣ 60 →
      A * (f * (1 + (k / f - 1) / h)) ≤ B) :
    A * occupancy e 60 k h ≤ B := by
  let W := (List.range' 1 k).filter (kernelOK e 60)
  let w (f : ℕ) := f * (1 + (k / f - 1) / h)
  have hW (f : ℕ) (hf : f ∈ W) : A * w f ≤ B := by
    obtain ⟨hr, hn⟩ := List.mem_filter.mp hf
    obtain ⟨j, hj, hEq⟩ := List.mem_range'.mp hr
    rw [kernelOK, Bool.and_eq_true, Bool.not_eq_true'] at hn
    obtain ⟨hdiv, hno⟩ := hn
    exact hterm f (by omega) (by omega) (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hdiv))
      (fun hd => Bool.false_ne_true (hno.symm.trans (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd))))
  change A * (W.foldr (fun f v => max (w f) v) 0) ≤ B
  revert hW
  generalize hEq : W = L
  clear hEq
  induction L with
  | nil => simp
  | cons f L ih =>
    intro hW
    have hf := hW f (List.mem_cons_self ..)
    have ht := ih fun g hg => hW g (List.mem_cons_of_mem _ hg)
    simp only [List.foldr_cons]
    rcases le_total (w f) (L.foldr (fun g v => max (w g) v) 0) with h | h
    · rw [max_eq_right h]
      exact ht
    · rw [max_eq_left h]
      exact hf

/-- One eligible label slot uses at most the half-support rank bound. -/
theorem shifted_occupancy_one (e : ℕ) :
    occupancy e 60 ((e + 1) / 2) 1 ≤ (e + 1) / 2 := by
  let k := (e + 1) / 2
  have h : 1 * occupancy e 60 k 1 ≤ k := by
    apply occupancy_le_of_terms
    intro f hf hfk _ _
    have hq : 0 < k / f := Nat.div_pos hfk hf
    rw [Nat.div_one, one_mul, show 1 + (k / f - 1) = k / f by omega, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  simpa [k] using h

private theorem shifted_occupancy_three {e : ℕ} (he : 43 ≤ e) (heodd : Odd e) :
    9 * occupancy e 60 ((e + 1) / 2) 3 ≤ 2 * e := by
  apply occupancy_le_of_terms
  intro f hf _ hfe hnot
  by_cases hf₁ : f = 1
  · subst f
    simp only [Nat.div_one, Nat.one_mul]
    omega
  let d := e / f
  let m := (e + 1) / 2
  have hfd : f * d = e := Nat.mul_div_cancel' hfe
  have hde : d ∣ e := ⟨f, by rw [Nat.mul_comm, hfd]⟩
  have hdo : Odd d := Odd.of_dvd_nat heodd hde
  have hd : 0 < d := by
    by_contra hn
    rw [Nat.eq_zero_of_not_pos hn, mul_zero] at hfd
    omega
  have hd₇ : 7 ≤ d := by
    by_contra! h
    change ¬ d ∣ 60 at hnot
    interval_cases d <;> exact hnot (by decide)
  obtain ⟨q, hq⟩ := hdo
  have hEq : 2 * ((q + 1) * f) = e + f := by rw [← hfd, hq]; ring
  have hmf : m < (q + 1) * f := by dsimp only [m]; omega
  have hm : m / f ≤ q := by
    have h := (Nat.div_lt_iff_lt_mul hf).mpr hmf
    omega
  have hterm : 9 * (1 + (m / f - 1) / 3) ≤ 2 * d := by omega
  change 9 * (f * (1 + (m / f - 1) / 3)) ≤ 2 * e
  calc
    _ = (9 * (1 + (m / f - 1) / 3)) * f := by ring
    _ ≤ (2 * d) * f := Nat.mul_le_mul_right f hterm
    _ = 2 * e := by rw [Nat.mul_assoc, Nat.mul_comm d f, hfd]

/-- The early two-label cap and the three ordinary occupancy bounds exclude
all large shifted orders without contracting the quotient. -/
theorem g15_shifted_large_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (he₀ : 43 ≤ e) (heodd : Odd e) (hs₀ : 256 / 825 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : 3 / 100 ≤ a) (ha₁ : a ≤ 17 / 200)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hcard : 2 * T.card + 1 = e)
    (hmiss : b ∉ T + T) (htail : ∀ c ∈ T, LabelTail U S e c (1 - 2 * s + 4 * a / 5)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  classical
  let ell := 2 * s - 4 * a / 5
  let D := 2 * ell - 1
  let H := max D (ell / 3)
  have he : 0 < e := by omega
  have hd : a < D := by dsimp [D, ell]; linarith only [hs₀, ha₁]
  have hD : D ≤ ell / 2 := by dsimp [D, ell]; linarith only [hs₁, ha₀]
  have hE : 0 ≤ ell := by dsimp [ell]; linarith only [hs₀, ha₁]
  have hh : D ≤ H := le_max_left _ _
  have hH : H ≤ ell / 2 := max_le hD (by linarith only [hE])
  have h2 : ell / 2 ≤ s := by dsimp [ell]; linarith only [ha₀]
  have h1 : s ≤ ell := by dsimp [ell]; linarith only [hs₀, ha₁]
  have htail' (c : ZMod e) (hc : c ∈ T) : LabelTail U S e c (1 - ell) := by
    simpa only [show 1 - ell = 1 - 2 * s + 4 * a / 5 by dsimp [ell]; ring] using htail c hc
  obtain ⟨V, z, hz, hmass, hearly, hcap⟩ := g15_shifted_label_widths hP h60 he
    (by linarith only [hs₀]) (by dsimp [ell]; linarith only [hs₁, ha₀]) hd hb hT₀ hcard hmiss htail'
  let m := (e + 1) / 2
  let k₁ := occupancy e 60 m 1
  let k₂ := occupancy e 60 m 2
  let k₃ := max 2 (occupancy e 60 m 3)
  let w (r : ZMod e) := z r - a
  have hw (r : ZMod e) (hr : r ∈ V) : 0 ≤ w r := sub_nonneg.mpr (hz r hr)
  let cut : ℕ → ℝ
    | 0 => 0
    | 1 => D - a
    | 2 => H - a
    | 3 => ell / 2 - a
    | _ => s - a
  let cap : ℕ → ℕ
    | 0 => 2
    | 1 => k₃
    | 2 => k₂
    | _ => k₁
  have hmono : Monotone cut := by
    apply monotone_nat_of_le_succ
    intro j
    match j with
    | 0 => exact sub_nonneg.mpr hd.le
    | 1 => exact sub_le_sub_right hh _
    | 2 => exact sub_le_sub_right hH _
    | 3 => exact sub_le_sub_right h2 _
    | j + 4 => exact le_rfl
  have hshift (t : ℝ) : (V.filter fun r => w r < t - a) = V.filter (fun r => z r < t) := by
    ext r
    simp only [Finset.mem_filter, w, sub_lt_sub_iff_right]
  have hc (j : ℕ) (hj : j < 4) : (V.filter fun r => w r < cut (j + 1)).card ≤ cap j := by
    interval_cases j
    · simpa only [cut, cap, hshift, D] using hearly
    · simp only [cut, cap, hshift]
      by_cases h : D ≤ ell / 3
      · rw [show H = ell / 3 from max_eq_right h]
        exact (hcap 3 (ell / 3) (by decide) (by norm_num; linarith)).trans (le_max_right _ _)
      · rw [show H = D from max_eq_left (le_of_not_ge h)]
        exact hearly.trans (le_max_left _ _)
    · simp only [cut, cap, hshift]
      exact hcap 2 (ell / 2) (by decide) (by norm_num; linarith)
    · simp only [cut, cap, hshift]
      exact hcap 1 s (by decide) (by simpa using h1)
  have hrect := width_le_cutoffRectangles V w cut 4 hmono rfl hw cap hc
  have hEq : (∑ r ∈ V, max 0 (cut 4 - w r)) = ∑ r ∈ V, max 0 (s - z r) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [show cut 4 - w r = s - z r by
      change (s - a) - (z r - a) = s - z r
      ring]
  rw [hEq] at hrect
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cut, cap, zero_add, sub_zero] at hrect
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have heR₀ : (43 : ℝ) ≤ e := by exact_mod_cast he₀
  have hk₃ : (k₃ : ℝ) ≤ (2 / 9) * e := by
    have hz := shifted_occupancy_three he₀ heodd
    have hz' : (9 : ℝ) * occupancy e 60 m 3 ≤ 2 * e := by exact_mod_cast hz
    simp only [k₃, Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith only [heR₀]) (by linarith only [hz'])
  have hk₂ : (k₂ : ℝ) ≤ (2 / 7) * e := by
    have hz := g15_rank_occupancy_large he₀ heodd
    have hz' : (7 : ℝ) * k₂ ≤ 2 * e := by exact_mod_cast hz
    linarith only [hz']
  have hk₁ : (k₁ : ℝ) ≤ (22 / 43) * e := by
    have hk := shifted_occupancy_one e
    have hme := Nat.div_mul_le_self (e + 1) 2
    have H : 2 * k₁ ≤ e + 1 := by dsimp [k₁, m]; omega
    have Hr : (2 : ℝ) * k₁ ≤ (e : ℝ) + 1 := by exact_mod_cast H
    linarith only [Hr, heR₀]
  have hk₀ : (2 : ℝ) ≤ (2 / 43) * e := by linarith only [heR₀]
  have hp₀ := mul_le_mul_of_nonneg_right hk₀ (sub_nonneg.mpr hd.le)
  have hp₁ := mul_le_mul_of_nonneg_right hk₃ (sub_nonneg.mpr (sub_le_sub_right hh a))
  have hp₂ := mul_le_mul_of_nonneg_right hk₂ (sub_nonneg.mpr (sub_le_sub_right hH a))
  have hp₃ := mul_le_mul_of_nonneg_right hk₁ (sub_nonneg.mpr (sub_le_sub_right h2 a))
  have hsum : (e : ℝ) * P s ≤ (e : ℝ) *
      ((2 / 43) * (D - a) + (2 / 9) * (H - D) +
        (2 / 7) * (ell / 2 - H) + (22 / 43) * (s - ell / 2)) := by
    push_cast at hrect
    nlinarith only [hmass, hrect, hp₀, hp₁, hp₂, hp₃]
  have hle := le_of_mul_le_mul_left hsum heR
  have hH' : ell / 3 ≤ H := le_max_right _ _
  dsimp [D, ell] at hle hH'
  linarith only [hle, hH', hs₀, hs₁, ha₀, ha₁]

end Erdos361.Row16
