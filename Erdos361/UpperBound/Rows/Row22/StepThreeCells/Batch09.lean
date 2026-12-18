module

public import Erdos361.UpperBound.Rows.Row22.StepThreePacking
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Step-three receiver boxes -/

@[expose] public section

open Filter

namespace Erdos361.Row22

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf72 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (2581 / 6720) ≤ s) (_hsu : s ≤ (27 / 70))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (439 / 10080)) : False := by
  have hpL : (101 / 7560) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (439 / 30240) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (101 / 2520) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (439 / 10080) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(9341 / 60480), (9341 / 60480), (1363 / 7560), (467 / 2160), (1153 / 4320), (9341 / 60480), (181 / 864), (467 / 2160)]
  let R : Fin 8 → ℝ := ![(1031 / 3780), (1363 / 7560), (467 / 2160), (1153 / 4320), (1031 / 3780), (181 / 864), (467 / 2160), (1031 / 3780)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (1031 / 3780) - P (9341 / 60480)) ≤ 3 * (1661 / 60480) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (9341 / 60480)) (T := (1031 / 3780))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (9341 / 60480)) (R := (1031 / 3780))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (1363 / 7560)) (R := (467 / 2160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (467 / 2160)) (R := (1153 / 4320))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (1153 / 4320)) (R := (1031 / 3780))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (9341 / 60480)) (R := (181 / 864))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (181 / 864)) (R := (467 / 2160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simp [excluded] at hi)
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, L, R, excluded] at h ⊢
    exact h
  have hW := second_window_le_of_shell (s := s) H.profile
    (by linarith only [_hsl, hau]) (by linarith only [_hsu, _hal]) hsh
  have h := profile_le_of_donor_caps H.profile H.divisible H.cutoff_lo H.cutoff_hi
    H.scale_lo H.scale_hi hau H.excess H.unsaturated hW (H.donor_mass ▸ hpR)
  norm_num [min_def] at h
  exact H.excess.not_ge (by linarith only [h, _hsl])

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf73 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (257 / 672) ≤ s) (_hsu : s ≤ (2581 / 6720))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (439 / 10080) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  have hpL : (269 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (439 / 30240) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (439 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (911 / 20160) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(1559 / 10080), (1559 / 10080), (43 / 240), (1633 / 7560), (673 / 2520), (1559 / 10080), (353 / 1680), (1633 / 7560)]
  let R : Fin 8 → ℝ := ![(16397 / 60480), (43 / 240), (1633 / 7560), (673 / 2520), (16397 / 60480), (353 / 1680), (1633 / 7560), (16397 / 60480)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (16397 / 60480) - P (1559 / 10080)) ≤ 3 * (107 / 4032) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (1559 / 10080)) (T := (16397 / 60480))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (1559 / 10080)) (R := (16397 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (43 / 240)) (R := (1633 / 7560))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (1633 / 7560)) (R := (673 / 2520))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (673 / 2520)) (R := (16397 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (1559 / 10080)) (R := (353 / 1680))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (353 / 1680)) (R := (1633 / 7560))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simp [excluded] at hi)
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, L, R, excluded] at h ⊢
    exact h
  have hW := second_window_le_of_shell (s := s) H.profile
    (by linarith only [_hsl, hau]) (by linarith only [_hsu, _hal]) hsh
  have h := profile_le_of_donor_caps H.profile H.divisible H.cutoff_lo H.cutoff_hi
    H.scale_lo H.scale_hi hau H.excess H.unsaturated hW (H.donor_mass ▸ hpR)
  norm_num [min_def] at h
  exact H.excess.not_ge (by linarith only [h, _hsl])

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf74 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (257 / 672) ≤ s) (_hsu : s ≤ (2581 / 6720))
    (_hal : (41 / 360) ≤ a) (_hau : a ≤ (31 / 270))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (439 / 10080) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  have hpL : (193 / 15120) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, _hau]
  have hpR : p ≤ (19 / 1344) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (439 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (19 / 448) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  linarith only [hwL, hwR]

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf75 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (2581 / 6720) ≤ s) (_hsu : s ≤ (27 / 70))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (439 / 10080) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  have hpL : (281 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (439 / 30240) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (439 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (59 / 1260) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(3151 / 20160), (3151 / 20160), (299 / 1680), (1307 / 6048), (5387 / 20160), (3151 / 20160), (471 / 2240), (1307 / 6048)]
  let R : Fin 8 → ℝ := ![(1031 / 3780), (299 / 1680), (1307 / 6048), (5387 / 20160), (1031 / 3780), (471 / 2240), (1307 / 6048), (1031 / 3780)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (1031 / 3780) - P (3151 / 20160)) ≤ 3 * (1579 / 60480) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (3151 / 20160)) (T := (1031 / 3780))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (3151 / 20160)) (R := (1031 / 3780))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (299 / 1680)) (R := (1307 / 6048))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (1307 / 6048)) (R := (5387 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (5387 / 20160)) (R := (1031 / 3780))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (3151 / 20160)) (R := (471 / 2240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (471 / 2240)) (R := (1307 / 6048))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simp [excluded] at hi)
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, L, R, excluded] at h ⊢
    exact h
  have hW := second_window_le_of_shell (s := s) H.profile
    (by linarith only [_hsl, hau]) (by linarith only [_hsu, _hal]) hsh
  have h := profile_le_of_donor_caps H.profile H.divisible H.cutoff_lo H.cutoff_hi
    H.scale_lo H.scale_hi hau H.excess H.unsaturated hW (H.donor_mass ▸ hpR)
  norm_num [min_def] at h
  exact H.excess.not_ge (by linarith only [h, _hsl])

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf76 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (2581 / 6720) ≤ s) (_hsu : s ≤ (27 / 70))
    (_hal : (41 / 360) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (439 / 10080) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  have hpL : (101 / 7560) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (439 / 30240) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (439 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (37 / 840) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(9341 / 60480), (9341 / 60480), (5389 / 30240), (68 / 315), (1007 / 3780), (9341 / 60480), (79 / 378), (68 / 315)]
  let R : Fin 8 → ℝ := ![(137 / 504), (5389 / 30240), (68 / 315), (1007 / 3780), (137 / 504), (79 / 378), (68 / 315), (137 / 504)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (137 / 504) - P (9341 / 60480)) ≤ 3 * (1607 / 60480) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (9341 / 60480)) (T := (137 / 504))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (9341 / 60480)) (R := (137 / 504))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (5389 / 30240)) (R := (68 / 315))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (68 / 315)) (R := (1007 / 3780))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (1007 / 3780)) (R := (137 / 504))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (9341 / 60480)) (R := (79 / 378))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (79 / 378)) (R := (68 / 315))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simp [excluded] at hi)
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, L, R, excluded] at h ⊢
    exact h
  have hW := second_window_le_of_shell (s := s) H.profile
    (by linarith only [_hsl, hau]) (by linarith only [_hsu, _hal]) hsh
  have h := profile_le_of_donor_caps H.profile H.divisible H.cutoff_lo H.cutoff_hi
    H.scale_lo H.scale_hi hau H.excess H.unsaturated hW (H.donor_mass ▸ hpR)
  norm_num [min_def] at h
  exact H.excess.not_ge (by linarith only [h, _hsl])

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf77 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (257 / 672) ≤ s) (_hsu : s ≤ (27 / 70))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (439 / 30240) ≤ p) (_hpu : p ≤ (11 / 630))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  have hpL : (439 / 30240) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (59 / 3780) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (439 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (59 / 1260) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(4621 / 30240), (4621 / 30240), (5347 / 30240), (3271 / 15120), (8077 / 30240), (4621 / 30240), (6341 / 30240), (3271 / 15120)]
  let R : Fin 8 → ℝ := ![(1031 / 3780), (5347 / 30240), (3271 / 15120), (8077 / 30240), (1031 / 3780), (6341 / 30240), (3271 / 15120), (1031 / 3780)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (1031 / 3780) - P (4621 / 30240)) ≤ 3 * (76 / 2835) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (4621 / 30240)) (T := (1031 / 3780))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (4621 / 30240)) (R := (1031 / 3780))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (5347 / 30240)) (R := (3271 / 15120))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (3271 / 15120)) (R := (8077 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (8077 / 30240)) (R := (1031 / 3780))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (4621 / 30240)) (R := (6341 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (6341 / 30240)) (R := (3271 / 15120))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simp [excluded] at hi)
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, L, R, excluded] at h ⊢
    exact h
  have hW := second_window_le_of_shell (s := s) H.profile
    (by linarith only [_hsl, hau]) (by linarith only [_hsu, _hal]) hsh
  have h := profile_le_of_donor_caps H.profile H.divisible H.cutoff_lo H.cutoff_hi
    H.scale_lo H.scale_hi hau H.excess H.unsaturated hW (H.donor_mass ▸ hpR)
  norm_num [min_def] at h
  exact H.excess.not_ge (by linarith only [h, _hsl])

end Erdos361.Row22
