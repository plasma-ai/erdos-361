module

public import Erdos361.UpperBound.Rows.Row16.FloorTrimGeometry
public import Erdos361.UpperBound.Rows.Row16.G15ShiftedLarge
import Erdos361.UpperBound.Rows.Row16.G15RankIntegral
import Erdos361.UpperBound.Rows.Row16.G15RankLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Large saturated orders in the floor-rounded reverse pairs -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Row16

open Certificates.Row16R40Envelope (occupancy)

/-- The normalized floor remainder loses no more than one sixth of `4s-1`. -/
theorem floorTrimLoss_le_sixth {s a : ℝ} (hs : 1 / 4 ≤ s) :
    floorTrimLoss s a ≤ (4 * s - 1) / 6 := by
  apply max_le (by linarith only [hs])
  linarith only [min_le_left (a / 2) (4 * s - 1 - 5 * a / 2),
    min_le_right (a / 2) (4 * s - 1 - 5 * a / 2)]

/-- At orders at least 43 the two early labels, the two-word cap and the
one-word cap give the required floor-rounded saturated-profile bound. -/
theorem floor_saturated_large_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (he : 43 ≤ e)
    (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825) (ha₁ : a ≤ 17 / 200)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC₀ : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s + floorTrimLoss s a)) :
    P s < (2 * s - 1 / 6) / 7 := by
  classical
  let δ := floorTrimLoss s a
  let ell := 2 * s - δ
  let D := 2 * ell - 1
  let L := ell / 2
  have hs : 0 ≤ s := by linarith only [hs₀]
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  have hδ₀ : 0 ≤ δ := le_max_left _ _
  have hδ₁ : δ ≤ a / 2 := max_le (by linarith only [ha]) (min_le_left _ _)
  have hδ₂ : δ ≤ (4 * s - 1) / 6 := floorTrimLoss_le_sixth (by linarith only [hs₀])
  have hH : 0 ≤ 1 - ell := by dsimp only [ell]; linarith only [hs₁, hδ₀]
  have hD₀ : a < D := by dsimp only [D, ell]; linarith only [hs₀, ha₁, hδ₁]
  have hD₁ : D ≤ L := by dsimp only [D, L, ell]; linarith only [hs₁, hδ₀]
  have hLs : L ≤ s := by dsimp only [L, ell]; linarith only [hδ₀]
  have hsell : s ≤ ell := by dsimp only [ell]; linarith only [hs₀, ha₁, hδ₁]
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have he43 : (43 : ℝ) ≤ e := Nat.cast_le.mpr he
  have hod : Odd e := ⟨C.card, by omega⟩
  have hTail : ∀ c ∈ C, LabelTail U S e c (1 - ell) := by
    simpa only [show 1 - ell = 1 - 2 * s + δ by dsimp only [ell]; ring] using htail
  obtain ⟨V, z, hz, hmass, hearly, hcap⟩ := g15_shifted_label_widths hP h60 (by omega)
    hs hH hD₀ hb hC₀ hcard hmiss hTail
  let k₂ := occupancy e 60 ((e + 1) / 2) 2
  let k₁ := occupancy e 60 ((e + 1) / 2) 1
  let cut (j : ℕ) := if j = 0 then 0 else if j = 1 then L - a else s - a
  let cap (j : ℕ) := if j = 0 then k₂ else k₁
  have hcut₀ : cut 0 = 0 := by simp [cut]
  have hcut₁ : cut 1 = L - a := by simp [cut]
  have hcut₂ : cut 2 = s - a := by simp [cut]
  have hcap₀ : cap 0 = k₂ := by simp [cap]
  have hcap₁ : cap 1 = k₁ := by simp [cap]
  have hmono : Monotone cut := by
    intro i j hij
    by_cases hi₀ : i = 0
    · rw [hi₀, hcut₀]
      unfold cut
      split_ifs <;> linarith only [hD₀, hD₁, hLs]
    · have hj₀ : j ≠ 0 := by omega
      by_cases hi₁ : i = 1
      · rw [hi₁, hcut₁]
        by_cases hj₁ : j = 1
        · rw [hj₁, hcut₁]
        · simpa [cut, hj₀, hj₁] using sub_le_sub_right hLs a
      · have hj₁ : j ≠ 1 := by omega
        simp [cut, hi₀, hj₀, hi₁, hj₁]
  have hOcc (j : ℕ) (hj : j < 2) : (V.filter fun r => z r - a < cut (j + 1)).card ≤ cap j := by
    have hjCases : j = 0 ∨ j = 1 := by omega
    rcases hjCases with rfl | rfl
    · simpa only [zero_add, hcut₁, sub_lt_sub_iff_right, hcap₀, k₂] using
        hcap 2 L (by decide) (by norm_num only [Nat.cast_ofNat]; dsimp only [L]; linarith)
    · simpa only [hcut₂, sub_lt_sub_iff_right, hcap₁, k₁] using
        hcap 1 s (by decide) (by simpa using hsell)
  have hD₂ : 0 ≤ D - a := sub_nonneg.mpr hD₀.le
  have hDK : D - a ≤ cut 2 := hcut₂ ▸ sub_le_sub_right (hD₁.trans hLs) a
  have h := width_le_splitRectangles V (fun r => z r - a) cut 2 hD₂ hDK hmono hcut₀
    (fun r hr => sub_nonneg.mpr (hz r hr)) cap 2 hOcc (by
      simpa only [sub_lt_sub_iff_right] using hearly)
  have hmass' : (e : ℝ) * P s ≤ ∑ r ∈ V, max 0 (cut 2 - (z r - a)) := by
    simpa only [hcut₂, sub_sub_sub_cancel_right] using hmass
  have hLo₀ : min (D - a) (cut 0) = 0 := by rw [hcut₀, min_eq_right hD₂]
  have hLo₁ : min (D - a) (cut 1) = D - a := by rw [hcut₁, min_eq_left (sub_le_sub_right hD₁ _)]
  have hLo₂ : min (D - a) (cut 2) = D - a := min_eq_left hDK
  have hHi₀ : max 0 (cut 0 - (D - a)) = 0 := by rw [hcut₀, zero_sub, max_eq_left (neg_nonpos.mpr hD₂)]
  have hHi₁ : max 0 (cut 1 - (D - a)) = L - D := by
    rw [hcut₁, sub_sub_sub_cancel_right, max_eq_right (sub_nonneg.mpr hD₁)]
  have hHi₂ : max 0 (cut 2 - (D - a)) = s - D := by
    rw [hcut₂, sub_sub_sub_cancel_right, max_eq_right (sub_nonneg.mpr (hD₁.trans hLs))]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hLo₀, hLo₁, hLo₂, hHi₀, hHi₁, hHi₂, sub_self, sub_zero, mul_zero, add_zero,
    hcap₀, hcap₁,
    show s - D - (L - D) = s - L by ring] at h
  have hk₂ : (k₂ : ℝ) ≤ 2 / 7 * e := by
    have hk : (7 : ℝ) * k₂ ≤ 2 * e := by exact_mod_cast g15_rank_occupancy_large he hod
    linarith only [hk]
  have hk₁ : (k₁ : ℝ) ≤ 22 / 43 * e := by
    have hk : 2 * k₁ ≤ e + 1 := by
      have hk' := shifted_occupancy_one e
      change k₁ ≤ (e + 1) / 2 at hk'
      omega
    have hk' : (2 : ℝ) * k₁ ≤ e + 1 := by exact_mod_cast hk
    linarith only [hk', he43]
  have hc₀ : ((min k₂ 2 : ℕ) : ℝ) * (D - a) ≤ 2 * (D - a) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hD₂
  have hc₁ := mul_le_mul_of_nonneg_right hk₂ (sub_nonneg.mpr hD₁)
  have hc₂ := mul_le_mul_of_nonneg_right hk₁ (sub_nonneg.mpr hLs)
  have hPcap : P s ≤ 2 * (D - a) / e + (2 / 7) * (L - D) + (22 / 43) * (s - L) := by
    calc
      P s ≤ (2 * (D - a) + (2 / 7 * (L - D)) * e + (22 / 43 * (s - L)) * e) / e := by
        apply (le_div_iff₀ heR).mpr
        rw [mul_comm (P s)]
        linarith only [hmass', h, hc₀, hc₁, hc₂,
          show (2 / 7 : ℝ) * e * (L - D) = (2 / 7 * (L - D)) * e by ring,
          show (22 / 43 : ℝ) * e * (s - L) = (22 / 43 * (s - L)) * e by ring]
      _ = _ := by rw [add_div, add_div, mul_div_cancel_right₀ _ heR.ne', mul_div_cancel_right₀ _ heR.ne']
  have hhead : 2 * (D - a) / (e : ℝ) ≤ 2 * (D - a) / 43 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) he43
  have hEq : 2 * (D - a) / 43 + (2 / 7) * (L - D) + (22 / 43) * (s - L) =
      2 * (4 * s - 1) / 43 + 2 * (1 - 3 * s) / 7 - 2 * a / 43 + (7 / 43 + 3 / 7) * δ := by
    dsimp only [D, L, ell]
    ring
  have herr : -2 * a / 43 + (7 / 43 + 3 / 7) * δ ≤ (3 / 43 + 3 / 7) * ((4 * s - 1) / 6) := by
    linarith only [hδ₁, hδ₂]
  have hScore : 2 * (D - a) / 43 + (2 / 7) * (L - D) + (22 / 43) * (s - L) < (2 * s - 1 / 6) / 7 := by
    rw [hEq]
    linarith only [herr, hs₀]
  exact hPcap.trans_lt ((add_le_add (add_le_add hhead le_rfl) le_rfl).trans_lt hScore)

end Erdos361.Row16
