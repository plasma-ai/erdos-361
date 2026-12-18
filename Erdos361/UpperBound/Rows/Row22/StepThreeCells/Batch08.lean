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
theorem stepThreeLeaf64 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (853 / 2240) ≤ s) (_hsu : s ≤ (257 / 672))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (439 / 30240) ≤ p) (_hpu : p ≤ (11 / 630))
    (_hwl : (439 / 10080) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  have hpL : (439 / 30240) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (439 / 30240) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (439 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (439 / 10080) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(9143 / 60480), (9143 / 60480), (5347 / 30240), (59 / 270), (9143 / 60480), (23 / 108), (59 / 270)]
  let R : Fin 7 → ℝ := ![(8149 / 30240), (5347 / 30240), (59 / 270), (8149 / 30240), (23 / 108), (59 / 270), (8149 / 30240)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (8149 / 30240) - P (9143 / 60480)) ≤ 3 * (4633 / 181440) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (9143 / 60480)) (T := (8149 / 30240))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (9143 / 60480)) (R := (8149 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (5347 / 30240)) (R := (59 / 270))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (59 / 270)) (R := (8149 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (9143 / 60480)) (R := (23 / 108))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (23 / 108)) (R := (59 / 270))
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
theorem stepThreeLeaf65 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (257 / 672) ≤ s) (_hsu : s ≤ (27 / 70))
    (_hal : (1 / 9) ≤ a) (hau : a ≤ (61 / 540))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (439 / 10080)) : False := by
  have hpL : (421 / 30240) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (439 / 30240) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (421 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (439 / 10080) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(4733 / 30240), (4733 / 30240), (1819 / 10080), (1657 / 7560), (4117 / 15120), (4733 / 30240), (3263 / 15120), (1657 / 7560)]
  let R : Fin 8 → ℝ := ![(173 / 630), (1819 / 10080), (1657 / 7560), (4117 / 15120), (173 / 630), (3263 / 15120), (1657 / 7560), (173 / 630)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (173 / 630) - P (4733 / 30240)) ≤ 3 * (5 / 189) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (4733 / 30240)) (T := (173 / 630))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (4733 / 30240)) (R := (173 / 630))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (1819 / 10080)) (R := (1657 / 7560))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (1657 / 7560)) (R := (4117 / 15120))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (4117 / 15120)) (R := (173 / 630))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (4733 / 30240)) (R := (3263 / 15120))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (3263 / 15120)) (R := (1657 / 7560))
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
theorem stepThreeLeaf66 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (257 / 672) ≤ s) (_hsu : s ≤ (2581 / 6720))
    (_hal : (1 / 9) ≤ a) (hau : a ≤ (61 / 540))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (439 / 10080) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  have hpL : (421 / 30240) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (439 / 30240) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (439 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (341 / 6720) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(4733 / 30240), (4733 / 30240), (259 / 1440), (2161 / 10080), (16033 / 60480), (4733 / 30240), (12617 / 60480), (2161 / 10080)]
  let R : Fin 8 → ℝ := ![(5503 / 20160), (259 / 1440), (2161 / 10080), (16033 / 60480), (5503 / 20160), (12617 / 60480), (2161 / 10080), (5503 / 20160)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (5503 / 20160) - P (4733 / 30240)) ≤ 3 * (991 / 36288) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (4733 / 30240)) (T := (5503 / 20160))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (4733 / 30240)) (R := (5503 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (259 / 1440)) (R := (2161 / 10080))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (2161 / 10080)) (R := (16033 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (16033 / 60480)) (R := (5503 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (4733 / 30240)) (R := (12617 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (12617 / 60480)) (R := (2161 / 10080))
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
theorem stepThreeLeaf67 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (2581 / 6720) ≤ s) (_hsu : s ≤ (27 / 70))
    (_hal : (1 / 9) ≤ a) (_hau : a ≤ (61 / 540))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (439 / 10080) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  linarith only [H.scale_lo, _hsl, _hau]

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf68 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (257 / 672) ≤ s) (_hsu : s ≤ (27 / 70))
    (_hal : (1 / 9) ≤ a) (hau : a ≤ (61 / 540))
    (_hpl : (439 / 30240) ≤ p) (_hpu : p ≤ (11 / 630))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  have hpL : (439 / 30240) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (11 / 630) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (439 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (11 / 210) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(4733 / 30240), (4733 / 30240), (1801 / 10080), (1081 / 5040), (8021 / 30240), (4733 / 30240), (6313 / 30240), (1081 / 5040)]
  let R : Fin 8 → ℝ := ![(173 / 630), (1801 / 10080), (1081 / 5040), (8021 / 30240), (173 / 630), (6313 / 30240), (1081 / 5040), (173 / 630)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (173 / 630) - P (4733 / 30240)) ≤ 3 * (311 / 11340) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (4733 / 30240)) (T := (173 / 630))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (4733 / 30240)) (R := (173 / 630))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (1801 / 10080)) (R := (1081 / 5040))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (1081 / 5040)) (R := (8021 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (8021 / 30240)) (R := (173 / 630))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (4733 / 30240)) (R := (6313 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (6313 / 30240)) (R := (1081 / 5040))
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
theorem stepThreeLeaf69 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (257 / 672) ≤ s) (_hsu : s ≤ (2581 / 6720))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (439 / 10080)) : False := by
  have hpL : (269 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (439 / 30240) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (269 / 6720) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (439 / 10080) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(1559 / 10080), (1559 / 10080), (10907 / 60480), (1313 / 6048), (5417 / 20160), (1559 / 10080), (1423 / 6720), (1313 / 6048)]
  let R : Fin 8 → ℝ := ![(16397 / 60480), (10907 / 60480), (1313 / 6048), (5417 / 20160), (16397 / 60480), (1423 / 6720), (1313 / 6048), (16397 / 60480)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (16397 / 60480) - P (1559 / 10080)) ≤ 3 * (241 / 9072) := by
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
              (L := (10907 / 60480)) (R := (1313 / 6048))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (1313 / 6048)) (R := (5417 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (5417 / 20160)) (R := (16397 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (1559 / 10080)) (R := (1423 / 6720))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (1423 / 6720)) (R := (1313 / 6048))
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
theorem stepThreeLeaf70 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (257 / 672) ≤ s) (_hsu : s ≤ (2581 / 6720))
    (_hal : (41 / 360) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (263 / 20160))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (439 / 10080)) : False := by
  have hpL : (193 / 15120) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (263 / 20160) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (193 / 5040) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (19 / 448) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(4621 / 30240), (4621 / 30240), (913 / 5040), (145 / 672), (16103 / 60480), (4621 / 30240), (12631 / 60480), (145 / 672)]
  let R : Fin 8 → ℝ := ![(5447 / 20160), (913 / 5040), (145 / 672), (16103 / 60480), (5447 / 20160), (12631 / 60480), (145 / 672), (5447 / 20160)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (5447 / 20160) - P (4621 / 30240)) ≤ 3 * (143 / 5184) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (4621 / 30240)) (T := (5447 / 20160))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (4621 / 30240)) (R := (5447 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (913 / 5040)) (R := (145 / 672))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (145 / 672)) (R := (16103 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (16103 / 60480)) (R := (5447 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (4621 / 30240)) (R := (12631 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (12631 / 60480)) (R := (145 / 672))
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
theorem stepThreeLeaf71 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (257 / 672) ≤ s) (_hsu : s ≤ (2581 / 6720))
    (_hal : (41 / 360) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (263 / 20160) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (439 / 10080)) : False := by
  have hpL : (263 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (19 / 1344) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (263 / 6720) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (19 / 448) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(4621 / 30240), (4621 / 30240), (727 / 4032), (3271 / 15120), (8077 / 30240), (4621 / 30240), (6341 / 30240), (3271 / 15120)]
  let R : Fin 8 → ℝ := ![(5447 / 20160), (727 / 4032), (3271 / 15120), (8077 / 30240), (5447 / 20160), (6341 / 30240), (3271 / 15120), (5447 / 20160)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (5447 / 20160) - P (4621 / 30240)) ≤ 3 * (41 / 1512) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (4621 / 30240)) (T := (5447 / 20160))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (4621 / 30240)) (R := (5447 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (727 / 4032)) (R := (3271 / 15120))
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
              (L := (8077 / 30240)) (R := (5447 / 20160))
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
