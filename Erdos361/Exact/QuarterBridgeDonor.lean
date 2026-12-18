module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Rows.T3.SmallTicket
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Erdos361.UpperBound.Rows.Row18.ThreeWindows

/-! # Three windows at equality below the quarter scale -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Row18

set_option maxHeartbeats 1000000 in
private theorem quarter_bridge_pure_arith {a s p Δ e q : ℝ} (he8 : 8 ≤ e) (hq : 2 ≤ q) (h3q : 3 * q ≤ e + 1)
    (hΔ : 0 < Δ) (heΔ : e * Δ ≤ a) (hr : 0 < s / 4 - a)
    (hG : 4 * s - 1 - 8 * a ≤ s / 4 - a) (hG7 : a + (4 * s - 1 - 8 * a) ≤ 7 * (s / 4 - a))
    (hF1 : e * p ≤ max 0 (s - 3 * a - a) +
      (q - 1) * max 0 (s - 3 * a - (1 - 3 * s + 5 * a + e * Δ)))
    (hF2 : (q - 1) * (a - max 0 (s - 2 * a - (1 - 3 * s + 5 * a + e * Δ))) ≤ a - e * Δ) :
    p + Δ < s / 4 - a := by
  set r := s / 4 - a with hrdef
  set G := 4 * s - 1 - 8 * a with hGdef
  have he : 0 < e := by linarith
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ s - 3 * a - a)] at hF1
  have hu : s - 3 * a - (1 - 3 * s + 5 * a + e * Δ) = G - e * Δ := by ring
  have hu' : s - 2 * a - (1 - 3 * s + 5 * a + e * Δ) = G - e * Δ + a := by ring
  rw [hu] at hF1
  rw [hu'] at hF2
  have heΔ0 : 0 < e * Δ := mul_pos he hΔ
  suffices h : e * (p + Δ) < e * r from lt_of_mul_lt_mul_left h he.le
  rcases le_total 0 (G - e * Δ) with hpos | hneg
  · -- No fiber loses its bottom: `e (p + Δ) ≤ 4r + (q - 1) G ≤ (q + 3) r < e r`.
    rw [max_eq_right hpos] at hF1
    have h₁ := mul_le_mul_of_nonneg_left hG (by linarith : (0 : ℝ) ≤ q - 1)
    have h₂ := mul_nonneg (by linarith : (0 : ℝ) ≤ q - 2) heΔ0.le
    have h₃ := mul_lt_mul_of_pos_right (by linarith : q + 3 < e) hr
    nlinarith
  · -- The nonzero short fibers lose `eΔ - G` each: `q eΔ ≤ a + (q - 1) G ≤ (q + 5) r`.
    rw [max_eq_left hneg] at hF1
    rcases le_total (G - e * Δ + a) 0 with hz | hz
    · rw [max_eq_left hz] at hF2
      nlinarith
    rw [max_eq_right hz] at hF2
    have h₁ := mul_le_mul_of_nonneg_left hG (by linarith : (0 : ℝ) ≤ q - 2)
    have h₂ : q * (e * Δ) ≤ (q + 5) * r := by nlinarith
    have h₃ : 2 * (e * Δ) ≤ 7 * r := by
      have hq0 : 0 < q := by linarith
      have h₄ := mul_le_mul_of_nonneg_right (by linarith : 2 * (q + 5) ≤ 7 * q) hr.le
      nlinarith
    have h₅ := mul_le_mul_of_nonneg_right he8 hr.le
    nlinarith

set_option maxHeartbeats 1000000 in
theorem quarter_bridge_donor_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n)
    (hhi : s < 4 / 9) (hR : P s = s / 4) (hsa : s / 5 ≤ a) (hG : (15 * s - 4) / 28 ≤ a)
    (has : a < s / 4) : P s - P (s - 3 * a) ≤ a := by
  classical
  by_contra! hgt
  have ha : 0 < a := by linarith
  set Δ := windowMass P a s + windowMass P a (s - a) + windowMass P a (s - 2 * a) - a with hΔdef
  have htel : windowMass P a s + windowMass P a (s - a) + windowMass P a (s - 2 * a) =
      P s - P (s - 3 * a) := by
    simp only [windowMass, show s - a - a = s - 2 * a by ring,
      show s - 2 * a - a = s - 3 * a by ring]
    ring
  have hΔ : 0 < Δ := by linarith
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  set tv : Fin 3 → ℝ := ![s, s - a, s - 2 * a] with htv
  have htv0 (i : Fin 3) : 0 ≤ tv i ∧ 2 * tv i ≤ 1 + a := by
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [htv] <;> linarith
  have htvsum : ∑ i, tv i = 3 * s - 3 * a := by
    simp [htv, Fin.sum_univ_three]
    ring
  obtain ⟨T, hTle, hTlim, hbudget, hnest, -⟩ := inwardTrim U S P _ a (fun n => n) 1 3 tv
    hP.toIsProfile hy hone (by linarith) (fun i => (htv0 i).1) (by rw [htvsum]; linarith)
  obtain ⟨e, b, A, θ, he0, heΔ, hθ, hev, ⟨-, hed, he4⟩, ⟨hA0, hAcard, -, hnestA⟩,
      ⟨hholes, hZA⟩, -, hpure⟩ :=
    T3.saturatedTriple 210 U S P a _ a Δ tv T hP h210 hy hTlim hbudget
      (fun i j h => Eventually.of_forall (hnest i j h))
      (by
        simp [htv, Fin.sum_univ_three, hΔdef]) hΔ
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) htv0)
  have he : (0 : ℝ) < e := by linarith
  have heΔ' : e * Δ ≤ a := by
    rw [le_div_iff₀ hΔ] at heΔ
    exact heΔ
  rw [htvsum] at hpure
  have h21 : A 2 ⊆ A 1 := hnestA 2 1 (by simp [htv]; linarith)
  have h10 : A 1 ⊆ A 0 := hnestA 1 0 (by simp [htv]; linarith)
  have hq1 : 1 ≤ (A 2).card := Finset.card_pos.mpr ⟨0, hA0 2⟩
  rcases hq1.eq_or_lt with hq | hq
  · -- A single short label: `a/2 + 3a/8 + a/e ≤ a`.
    have h₀ := T3.windowMass_le_half hP ha (show 2 * s ≤ 1 + a by linarith)
    have h₁ := windowMass_le_threeEighths hP h210 ha (t := s - a) (by linarith) (by linarith)
    have h₂ := hZA 2
    simp [htv, ← hq] at h₂
    have h₃ : a / e ≤ a / 8 := div_le_div_of_nonneg_left ha.le (by norm_num) he8
    linarith
  -- At least two short labels.
  have hq2 : (2 : ℝ) ≤ (A 2).card := by exact_mod_cast hq
  have h3q : 3 * ((A 2).card : ℝ) ≤ e + 1 := by
    have := Finset.card_le_card h21
    have := Finset.card_le_card h10
    rw [Fin.sum_univ_three] at hAcard
    exact_mod_cast (by omega : 3 * (A 2).card ≤ e + 1)
  have hs3 : 0 ≤ s - 3 * a := by linarith
  -- The prefix through `s - 3a` has labels in `A₂` and is pure below the height.
  have hT2 := hTlim 2
  simp [htv] at hT2
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊(s - 3 * a) * n⌋₊ → (z : ZMod e) ∈ A 2 := by
    filter_upwards [hev, hT2.eventually (lt_mem_nhds (show s - 3 * a < s - 2 * a by linarith)),
      hl (eventually_gt_atTop 0)] with n hn hTn hn0
    obtain ⟨hey, -, hrow, -⟩ := hn
    intro z hz hzτ
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hzT : z ≤ T 2 n := by
      have h₁ : (z : ℝ) ≤ (s - 3 * a) * n :=
        (Nat.cast_le.mpr hzτ).trans (Nat.floor_le (mul_nonneg hs3 hn'.le))
      have h₂ : (s - 3 * a) * n < T 2 n := by rwa [lt_div_iff₀ hn'] at hTn
      exact_mod_cast (h₁.trans h₂.le)
    rw [← hrow 2, ← ZMod.cast_natCast hey z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  have hF1 := mul_profile_le_of_pure hP hs3 (by linarith) (hA0 2) hθ hlab hpure
  -- The nonzero short fibers lie above the purity height.
  let H (n : ℕ) : ℝ := (1 - (3 * s - 3 * a) + 2 * a + e * Δ) * n - θ n
  have hrow : ∀ᶠ n in U, ((A 2).card - 1 : ℝ) * ((leastPositive (S n) : ℝ) / n -
      max 0 ((T 2 n : ℝ) / n - H n / n + (e : ℝ) / n)) ≤
        (e * ∑ i, ∑ β ∈ A i, (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ)) / n := by
    filter_upwards [hev, hpure, hl (eventually_gt_atTop 0)] with n hn hpn hn0
    obtain ⟨hex, -, -, -⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hT2n : (T 2 n : ℝ) ≤ n := (hTle 2 n).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg n) (by simp [htv]; linarith))
    have hα (β : ZMod e) (hβ : β ∈ (A 2).erase 0) :
        (leastPositive (S n) : ℝ) - max 0 ((T 2 n : ℝ) - H n + e) ≤
          e * (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ) := by
      refine (sub_le_sub_left (max_le_max le_rfl (by linarith [Int.le_ceil (H n)])) _).trans
        (le_mul_windowHoles (lo := ⌈H n⌉) hex fun z hz => ?_)
      simp only [windowFiber, Finset.mem_filter, mem_lastWindow] at hz
      obtain ⟨⟨hzT, -⟩, hzβ, hzS⟩ := hz
      have hzn : z ≤ n := by
        have : (z : ℝ) ≤ n := (Nat.cast_le.mpr hzT).trans hT2n
        exact_mod_cast this
      have hlt := hpn z hzS hzn (by rw [hzβ]; exact Finset.ne_of_mem_erase hβ)
      exact Int.ceil_le.mpr (by exact_mod_cast hlt.le)
    have hsum := Finset.sum_le_sum hα
    rw [Finset.sum_const, Finset.card_erase_of_mem (hA0 2), nsmul_eq_mul, Nat.cast_sub hq1,
      Nat.cast_one] at hsum
    have hsub : ∑ β ∈ (A 2).erase 0,
        (e : ℝ) * (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ) ≤
          e * ∑ β ∈ A 2, (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 (A 2))
        fun _ _ _ => by positivity
    have hslot : ∑ β ∈ A 2, (windowHoles (S n) (leastPositive (S n)) e (T 2 n) β : ℝ) ≤
        ∑ i, ∑ β ∈ A i, (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ) :=
      Finset.single_le_sum (f := fun i => ∑ β ∈ A i,
        (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ))
        (fun i _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ 2)
    have hslot' := mul_le_mul_of_nonneg_left hslot (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    have hm : max 0 ((T 2 n : ℝ) / n - H n / n + (e : ℝ) / n) =
        max 0 ((T 2 n : ℝ) - H n + e) / n := by
      rw [← max_div_div_right hn'.le, zero_div]
      congr 1
      ring
    rw [hm]
    calc ((A 2).card - 1 : ℝ) * ((leastPositive (S n) : ℝ) / n -
          max 0 ((T 2 n : ℝ) - H n + e) / n) =
          (((A 2).card - 1 : ℝ) * ((leastPositive (S n) : ℝ) -
            max 0 ((T 2 n : ℝ) - H n + e))) / n := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hn'.le
  -- The limits.
  have hzero : ∀ r : ℝ, Tendsto (fun m : ℕ => r / m) U (𝓝 0) := fun r =>
    (tendsto_const_div_atTop_nhds_zero_nat r).mono_left hl
  have hH : Tendsto (fun n => H n / n) U (𝓝 (1 - (3 * s - 3 * a) + 2 * a + e * Δ)) := by
    have h := (hone.const_mul (1 - (3 * s - 3 * a) + 2 * a + e * Δ)).sub hθ
    rw [mul_one, sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    show (1 - (3 * s - 3 * a) + 2 * a + e * Δ) * ((n : ℝ) / n) - θ n / n =
      ((1 - (3 * s - 3 * a) + 2 * a + e * Δ) * n - θ n) / n
    rw [sub_div, mul_div_assoc]
  have hL := (hP.scale.sub ((tendsto_const_nhds (x := (0 : ℝ))).max
    ((hT2.sub hH).add (hzero e)))).const_mul ((A 2).card - 1 : ℝ)
  have hR : Tendsto (fun n => (e * ∑ i, ∑ β ∈ A i,
      (windowHoles (S n) (leastPositive (S n)) e (T i n) β : ℝ)) / n) U (𝓝 (e * (a / e - Δ))) := by
    simpa only [mul_div_assoc] using hholes.const_mul (e : ℝ)
  have hF2 := le_of_tendsto_of_tendsto hL hR hrow
  have hea : (e : ℝ) * (a / e - Δ) = a - e * Δ := by field_simp
  rw [add_zero, hea] at hF2
  rw [show 1 - (3 * s - 3 * a) + 2 * a + e * Δ = 1 - 3 * s + 5 * a + e * Δ by ring] at hF1 hF2
  have hfin := quarter_bridge_pure_arith he8 hq2 h3q hΔ heΔ' (by linarith) (by linarith) (by linarith) hF1 hF2
  linarith

end Erdos361.Reciprocal
