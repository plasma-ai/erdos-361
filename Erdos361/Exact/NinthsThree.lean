module

public import Erdos361.Exact.NinthsData
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row18.ThreeWindows
import Erdos361.UpperBound.Rows.Row25.HighWords
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Three consecutive windows at four ninths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

/-- Count the prefix at both ends of the shortest window. Here `x` is
the excess times the order, and `y` is the signed distance from the purity
height to the lower endpoint of that window. -/
private theorem ninths_three_arith {a r e q x y : ℝ}
    (hr : 0 < r) (ha : 0 < a) (he : 8 ≤ e) (hq : 2 ≤ q) (hq' : 3 * q ≤ e + 1)
    (hx : 0 < x) (hy : y + x ≤ r) (hy' : a + y + x = 7 * r)
    (hl : e * r - x ≤ 4 * r + (q - 1) * max 0 y)
    (hu : e * r + (q - 1) * a ≤ 4 * r + a + (q - 1) * max 0 (a + y)) : False := by
  have h8 := mul_le_mul_of_nonneg_right he hr.le
  rcases le_total 0 y with h | h
  · rw [max_eq_right h] at hl
    have h₁ := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ q - 1)
    have h₂ := mul_nonneg (by linarith : 0 ≤ q - 2) hx.le
    have h₃ := mul_lt_mul_of_pos_right (by linarith : q + 3 < e) hr
    nlinarith only [hl, h₁, h₂, h₃]
  rw [max_eq_left h, mul_zero, add_zero] at hl
  rcases le_total 0 (a + y) with h' | h'
  · rw [max_eq_right h'] at hu
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ q - 2) h
    nlinarith only [hl, hu, h₁, hy', h8, hr]
  rw [max_eq_left h', mul_zero, add_zero] at hu
  nlinarith only [hu, h8, hr, mul_nonneg (by linarith : 0 ≤ q - 2) ha.le]

/-- If the residual prefix were smaller, the last three windows would
have positive excess. The pure prefix counts through `s - 3a` and
`s - 2a` contradict the resulting order and support bounds. -/
theorem ninths_three {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : NinthsData U S P a) (hc : NinthsCap U S P)
    (ha : 2 / 21 ≤ a) (hu : a < 1 / 9) : 1 / 9 - a ≤ P (4 / 9 - 3 * a) := by
  by_contra! hlt
  have ha0 : 0 < a := by linarith
  have h210 := D.hS.mono fun _ h => h.1
  have hy := leastPositive_actualPeriod D.hP ha0
  have hm := D.hm
  generalize hs : (4 / 9 : ℝ) = s at hlt hm
  set Δ := 1 / 9 - a - P (s - 3 * a) with hΔdef
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  let t : Fin 3 → ℝ := ![s, s - a, s - 2 * a]
  have ht (i : Fin 3) : 0 ≤ t i ∧ 2 * t i ≤ 1 + a := by
    fin_cases i <;> simp [t] <;> constructor <;> linarith
  have hsum : ∑ i, t i = 3 * s - 3 * a := by simp [Fin.sum_univ_three, t]; ring
  have hw : ∑ i, windowMass P a (t i) = a + Δ := by
    simp [Fin.sum_univ_three, t, windowMass, show s - a - a = s - 2 * a by ring,
      show s - 2 * a - a = s - 3 * a by ring]
    linarith only [hm, hΔdef]
  -- The budget is strict, so the three actual floors need no inward trim.
  let T (i : Fin 3) (n : ℕ) := ⌊t i * n⌋₊
  have hT (i : Fin 3) : Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (t i)) :=
    tendsto_div_of_abs_sub_le D.hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (ht i).1))
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) D.hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hb := Row25.high_floorBudget D.hP hy hone (fun i => (ht i).1) (by linarith)
  obtain ⟨e, _, A, θ, he0, _, hθ, hev, ⟨_, hed, he4⟩, ⟨hA0, hcard, _, hnest⟩,
      ⟨_, hZA⟩, _, hpure⟩ :=
    T3.saturatedTriple 210 U S P a _ a Δ t T D.hP h210 hy hT hb
      (fun _ _ h => Eventually.of_forall fun n =>
        Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))) hw hΔ
  have he8 : (8 : ℝ) ≤ e := by
    exact_mod_cast T3.eight_le_of_not_dvd_210 he0 hed (he4 (by norm_num) ht)
  have he : (0 : ℝ) < e := by linarith
  have hq : 1 ≤ (A 2).card := Finset.card_pos.mpr ⟨0, hA0 2⟩
  rcases hq.eq_or_lt with hq | hq
  · have h₀ := hc hy s 0 (by linarith) le_rfl (by linarith) (by linarith)
    have hz : 0 ≤ windowMass P a 0 :=
      sub_nonneg.mpr (profile_monotone D.hP.toIsProfile (by linarith))
    have h₁ := Row18.windowMass_le_threeEighths D.hP h210 ha0 (t := s - a)
      (by linarith) (by linarith)
    have h₂ := hZA 2
    simp [t, ← hq] at h₂
    have h₃ : a / e ≤ a / 8 := div_le_div_of_nonneg_left ha0.le (by norm_num) he8
    simp [Fin.sum_univ_three, t] at hw
    linarith
  rw [Fin.sum_univ_three] at hcard
  have hq' : 3 * ((A 2).card : ℝ) ≤ e + 1 := by
    have h21 := Finset.card_le_card (hnest 2 1 (by simp [t]; linarith))
    have h10 := Finset.card_le_card (hnest 1 0 (by simp [t]; linarith))
    exact_mod_cast (by omega : 3 * (A 2).card ≤ e + 1)
  let H := 1 - (3 * s - 3 * a) + 2 * a + e * Δ
  rw [hsum] at hpure
  have hprefix (u : ℝ) (hl : a ≤ u) (hu : u ≤ s - 2 * a) :
      e * P u ≤ u - a + ((A 2).card - 1 : ℝ) * max 0 (u - H) := by
    have hlab : ∀ᶠ n in U, ∀ z ∈ S n, z ≤ ⌊u * n⌋₊ → (z : ZMod e) ∈ A 2 := by
      filter_upwards [hev] with n hn
      intro z hz hz'
      rw [← hn.2.2.1 2, ← ZMod.cast_natCast hn.1 z]
      exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz
        (hz'.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n)))))
    have h := Row18.mul_profile_le_of_pure D.hP (ha0.le.trans hl) (by linarith)
      (hA0 2) hθ hlab hpure
    rw [max_eq_right (sub_nonneg.mpr hl)] at h
    exact h
  -- The capacities of the first two windows force mass below them.
  have hlow : e * (1 / 9 - a) + ((A 2).card - 1 : ℝ) * a ≤ e * P (s - 2 * a) := by
    have h₀ := (le_div_iff₀ he).mp (hZA 0)
    have h₁ := (le_div_iff₀ he).mp (hZA 1)
    simp [t, windowMass, show s - a - a = s - 2 * a by ring, hm] at h₀ h₁
    have hcard' : ((A 0).card : ℝ) + (A 1).card + (A 2).card = e + 1 := by
      exact_mod_cast hcard
    nlinarith only [h₀, h₁, congrArg (fun x : ℝ => x * a) hcard']
  refine ninths_three_arith (sub_pos.mpr hu) ha0 he8 (by exact_mod_cast hq) hq'
    (mul_pos he hΔ) (y := s - 3 * a - H) ?_ ?_ ?_ ?_
  · unfold H; linarith
  · unfold H; linarith
  · have h := hprefix (s - 3 * a) (by linarith) (by linarith)
    rw [hΔdef]
    linarith only [h, hs]
  · have h := hprefix (s - 2 * a) (by linarith) le_rfl
    rw [show a + (s - 3 * a - H) = s - 2 * a - H by ring]
    linarith only [h, hs, hlow]

end Erdos361.Reciprocal
