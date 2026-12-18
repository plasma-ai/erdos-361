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
theorem stepThreeLeaf24 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (5107 / 13440))
    (_hal : (41 / 360) ≤ a) (hau : a ≤ (247 / 2160))
    (_hpl : (1489 / 120960) ≤ p) (_hpu : p ≤ (263 / 20160))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (1489 / 120960) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (103 / 8064) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (1489 / 40320) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (103 / 2688) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(65 / 432), (65 / 432), (2453 / 13440), (157 / 720), (65 / 432), (919 / 4320), (157 / 720)]
  let R : Fin 7 → ℝ := ![(10729 / 40320), (2453 / 13440), (157 / 720), (10729 / 40320), (919 / 4320), (157 / 720), (10729 / 40320)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (10729 / 40320) - P (65 / 432)) ≤ 3 * (173 / 6480) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (65 / 432)) (T := (10729 / 40320))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (65 / 432)) (R := (10729 / 40320))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (2453 / 13440)) (R := (157 / 720))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (157 / 720)) (R := (10729 / 40320))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (65 / 432)) (R := (919 / 4320))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (919 / 4320)) (R := (157 / 720))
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
theorem stepThreeLeaf25 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (3401 / 8960))
    (_hal : (247 / 2160) ≤ a) (hau : a ≤ (11 / 96))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (1489 / 120960))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (1489 / 40320)) : False := by
  have hpL : (3 / 256) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (589 / 48384) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (9 / 256) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (589 / 16128) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(3 / 20), (3 / 20), (6353 / 34560), (2635 / 12096), (3 / 20), (1711 / 8064), (2635 / 12096)]
  let R : Fin 7 → ℝ := ![(64163 / 241920), (6353 / 34560), (2635 / 12096), (64163 / 241920), (1711 / 8064), (2635 / 12096), (64163 / 241920)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (64163 / 241920) - P (3 / 20)) ≤ 3 * (9823 / 362880) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (3 / 20)) (T := (64163 / 241920))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (3 / 20)) (R := (64163 / 241920))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (6353 / 34560)) (R := (2635 / 12096))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (2635 / 12096)) (R := (64163 / 241920))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (3 / 20)) (R := (1711 / 8064))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (1711 / 8064)) (R := (2635 / 12096))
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
theorem stepThreeLeaf26 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (3401 / 8960))
    (_hal : (11 / 96) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (1489 / 120960))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (1489 / 40320)) : False := by
  have hpL : (5 / 432) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (107 / 8960) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (5 / 144) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (321 / 8960) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(323 / 2160), (323 / 2160), (53 / 288), (2927 / 13440), (323 / 2160), (51253 / 241920), (2927 / 13440)]
  let R : Fin 7 → ℝ := ![(7123 / 26880), (53 / 288), (2927 / 13440), (7123 / 26880), (51253 / 241920), (2927 / 13440), (7123 / 26880)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (7123 / 26880) - P (323 / 2160)) ≤ 3 * (3953 / 145152) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (323 / 2160)) (T := (7123 / 26880))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (323 / 2160)) (R := (7123 / 26880))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (53 / 288)) (R := (2927 / 13440))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (2927 / 13440)) (R := (7123 / 26880))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (323 / 2160)) (R := (51253 / 241920))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (51253 / 241920)) (R := (2927 / 13440))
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
theorem stepThreeLeaf27 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (3401 / 8960) ≤ s) (_hsu : s ≤ (5107 / 13440))
    (_hal : (247 / 2160) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (1489 / 120960))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (1489 / 40320)) : False := by
  have hpL : (709 / 60480) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (1489 / 120960) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (709 / 20160) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (1489 / 40320) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(7255 / 48384), (7255 / 48384), (11117 / 60480), (2629 / 12096), (7255 / 48384), (25547 / 120960), (2629 / 12096)]
  let R : Fin 7 → ℝ := ![(32131 / 120960), (11117 / 60480), (2629 / 12096), (32131 / 120960), (25547 / 120960), (2629 / 12096), (32131 / 120960)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (32131 / 120960) - P (7255 / 48384)) ≤ 3 * (1325 / 48384) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (7255 / 48384)) (T := (32131 / 120960))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (7255 / 48384)) (R := (32131 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (11117 / 60480)) (R := (2629 / 12096))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (2629 / 12096)) (R := (32131 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (7255 / 48384)) (R := (25547 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (25547 / 120960)) (R := (2629 / 12096))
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
theorem stepThreeLeaf28 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (3401 / 8960))
    (_hal : (247 / 2160) ≤ a) (_hau : a ≤ (31 / 270))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (1489 / 120960))
    (_hwl : (1489 / 40320) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (5 / 432) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, _hau]
  have hpR : p ≤ (589 / 48384) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (1489 / 40320) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (589 / 16128) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  linarith only [hwL, hwR]

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf29 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (3401 / 8960) ≤ s) (_hsu : s ≤ (5107 / 13440))
    (_hal : (247 / 2160) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (1489 / 120960))
    (_hwl : (1489 / 40320) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (709 / 60480) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (1489 / 120960) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (1489 / 40320) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (1489 / 40320) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(7255 / 48384), (7255 / 48384), (22163 / 120960), (2629 / 12096), (7255 / 48384), (25547 / 120960), (2629 / 12096)]
  let R : Fin 7 → ℝ := ![(32131 / 120960), (22163 / 120960), (2629 / 12096), (32131 / 120960), (25547 / 120960), (2629 / 12096), (32131 / 120960)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (32131 / 120960) - P (7255 / 48384)) ≤ 3 * (2819 / 103680) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (7255 / 48384)) (T := (32131 / 120960))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (7255 / 48384)) (R := (32131 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (22163 / 120960)) (R := (2629 / 12096))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (2629 / 12096)) (R := (32131 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (7255 / 48384)) (R := (25547 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (25547 / 120960)) (R := (2629 / 12096))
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
theorem stepThreeLeaf30 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (5107 / 13440))
    (_hal : (247 / 2160) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (1489 / 120960) ≤ p) (_hpu : p ≤ (263 / 20160))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (1489 / 120960) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (1489 / 120960) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (1489 / 40320) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (1489 / 40320) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(323 / 2160), (323 / 2160), (22021 / 120960), (59 / 270), (323 / 2160), (23 / 108), (59 / 270)]
  let R : Fin 7 → ℝ := ![(32131 / 120960), (22021 / 120960), (59 / 270), (32131 / 120960), (23 / 108), (59 / 270), (32131 / 120960)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (32131 / 120960) - P (323 / 2160)) ≤ 3 * (43 / 1620) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (323 / 2160)) (T := (32131 / 120960))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (323 / 2160)) (R := (32131 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (22021 / 120960)) (R := (59 / 270))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (59 / 270)) (R := (32131 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (323 / 2160)) (R := (23 / 108))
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
theorem stepThreeLeaf31 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (5107 / 13440) ≤ s) (_hsu : s ≤ (853 / 2240))
    (_hal : (41 / 360) ≤ a) (hau : a ≤ (247 / 2160))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (1489 / 120960))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (1471 / 120960) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (1489 / 120960) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (1471 / 40320) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (263 / 6720) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(18299 / 120960), (18299 / 120960), (2459 / 13440), (4379 / 20160), (18299 / 120960), (25579 / 120960), (4379 / 20160)]
  let R : Fin 7 → ℝ := ![(5381 / 20160), (2459 / 13440), (4379 / 20160), (5381 / 20160), (25579 / 120960), (4379 / 20160), (5381 / 20160)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (5381 / 20160) - P (18299 / 120960)) ≤ 3 * (2461 / 90720) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (18299 / 120960)) (T := (5381 / 20160))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (18299 / 120960)) (R := (5381 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (2459 / 13440)) (R := (4379 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (4379 / 20160)) (R := (5381 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (18299 / 120960)) (R := (25579 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (25579 / 120960)) (R := (4379 / 20160))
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
