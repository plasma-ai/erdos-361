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
theorem stepThreeLeaf08 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (853 / 2240) ≤ s) (_hsu : s ≤ (257 / 672))
    (_hal : (121 / 1080) ≤ a) (hau : a ≤ (61 / 540))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (439 / 10080) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  have hpL : (403 / 30240) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (439 / 30240) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (439 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (467 / 10080) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(9367 / 60480), (9367 / 60480), (5447 / 30240), (817 / 3780), (253 / 945), (9367 / 60480), (1597 / 7560), (817 / 3780)]
  let R : Fin 8 → ℝ := ![(8177 / 30240), (5447 / 30240), (817 / 3780), (253 / 945), (8177 / 30240), (1597 / 7560), (817 / 3780), (8177 / 30240)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (8177 / 30240) - P (9367 / 60480)) ≤ 3 * (229 / 8640) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (9367 / 60480)) (T := (8177 / 30240))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (9367 / 60480)) (R := (8177 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (5447 / 30240)) (R := (817 / 3780))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (817 / 3780)) (R := (253 / 945))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (253 / 945)) (R := (8177 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (9367 / 60480)) (R := (1597 / 7560))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (1597 / 7560)) (R := (817 / 3780))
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
theorem stepThreeLeaf09 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (257 / 672))
    (_hal : (1 / 9) ≤ a) (hau : a ≤ (61 / 540))
    (_hpl : (439 / 30240) ≤ p) (_hpu : p ≤ (11 / 630))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (11 / 210)) : False := by
  have hpL : (439 / 30240) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (11 / 672) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (439 / 10080) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (11 / 224) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(331 / 2160), (331 / 2160), (1801 / 10080), (13 / 60), (29 / 108), (331 / 2160), (229 / 1080), (13 / 60)]
  let R : Fin 8 → ℝ := ![(547 / 2016), (1801 / 10080), (13 / 60), (29 / 108), (547 / 2016), (229 / 1080), (13 / 60), (547 / 2016)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (547 / 2016) - P (331 / 2160)) ≤ 3 * (173 / 6480) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (331 / 2160)) (T := (547 / 2016))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (331 / 2160)) (R := (547 / 2016))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (1801 / 10080)) (R := (13 / 60))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (13 / 60)) (R := (29 / 108))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (29 / 108)) (R := (547 / 2016))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (331 / 2160)) (R := (229 / 1080))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (229 / 1080)) (R := (13 / 60))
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
theorem stepThreeLeaf10 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (5107 / 13440))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (49 / 432))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (263 / 20160))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (43 / 3456) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (263 / 20160) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (43 / 1152) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (263 / 6720) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(329 / 2160), (329 / 2160), (3163 / 17280), (4409 / 20160), (329 / 2160), (25961 / 120960), (4409 / 20160)]
  let R : Fin 7 → ℝ := ![(32299 / 120960), (3163 / 17280), (4409 / 20160), (32299 / 120960), (25961 / 120960), (4409 / 20160), (32299 / 120960)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (32299 / 120960) - P (329 / 2160)) ≤ 3 * (683 / 25920) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (329 / 2160)) (T := (32299 / 120960))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (329 / 2160)) (R := (32299 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (3163 / 17280)) (R := (4409 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (4409 / 20160)) (R := (32299 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (329 / 2160)) (R := (25961 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (25961 / 120960)) (R := (4409 / 20160))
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
theorem stepThreeLeaf11 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (5107 / 13440))
    (_hal : (49 / 432) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (1489 / 120960))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (7 / 576) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (1489 / 120960) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (7 / 192) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (263 / 6720) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(109 / 720), (109 / 720), (317 / 1728), (1097 / 5040), (109 / 720), (2143 / 10080), (1097 / 5040)]
  let R : Fin 7 → ℝ := ![(32243 / 120960), (317 / 1728), (1097 / 5040), (32243 / 120960), (2143 / 10080), (1097 / 5040), (32243 / 120960)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (32243 / 120960) - P (109 / 720)) ≤ 3 * (1399 / 51840) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (109 / 720)) (T := (32243 / 120960))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (109 / 720)) (R := (32243 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (317 / 1728)) (R := (1097 / 5040))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (1097 / 5040)) (R := (32243 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (109 / 720)) (R := (2143 / 10080))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (2143 / 10080)) (R := (1097 / 5040))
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
theorem stepThreeLeaf12 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (5107 / 13440))
    (_hal : (49 / 432) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (1489 / 120960) ≤ p) (_hpu : p ≤ (263 / 20160))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (1489 / 40320)) : False := by
  have hpL : (1489 / 120960) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (1489 / 120960) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (1489 / 40320) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (1489 / 40320) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(109 / 720), (109 / 720), (22133 / 120960), (79 / 360), (109 / 720), (31 / 144), (79 / 360)]
  let R : Fin 7 → ℝ := ![(32243 / 120960), (22133 / 120960), (79 / 360), (32243 / 120960), (31 / 144), (79 / 360), (32243 / 120960)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (32243 / 120960) - P (109 / 720)) ≤ 3 * (17 / 648) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (109 / 720)) (T := (32243 / 120960))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (109 / 720)) (R := (32243 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (22133 / 120960)) (R := (79 / 360))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (79 / 360)) (R := (32243 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (109 / 720)) (R := (31 / 144))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (31 / 144)) (R := (79 / 360))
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
theorem stepThreeLeaf13 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (3401 / 8960))
    (_hal : (49 / 432) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (1489 / 120960) ≤ p) (_hpu : p ≤ (263 / 20160))
    (_hwl : (1489 / 40320) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (1489 / 120960) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (263 / 20160) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (1489 / 40320) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (263 / 6720) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(109 / 720), (109 / 720), (22133 / 120960), (13183 / 60480), (109 / 720), (8591 / 40320), (13183 / 60480)]
  let R : Fin 7 → ℝ := ![(64387 / 241920), (22133 / 120960), (13183 / 60480), (64387 / 241920), (8591 / 40320), (13183 / 60480), (64387 / 241920)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (64387 / 241920) - P (109 / 720)) ≤ 3 * (19297 / 725760) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (109 / 720)) (T := (64387 / 241920))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (109 / 720)) (R := (64387 / 241920))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (22133 / 120960)) (R := (13183 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (13183 / 60480)) (R := (64387 / 241920))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (109 / 720)) (R := (8591 / 40320))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (8591 / 40320)) (R := (13183 / 60480))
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
theorem stepThreeLeaf14 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (3401 / 8960) ≤ s) (_hsu : s ≤ (5107 / 13440))
    (_hal : (49 / 432) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (1489 / 120960) ≤ p) (_hpu : p ≤ (263 / 20160))
    (_hwl : (1489 / 40320) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (1489 / 120960) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (263 / 20160) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (1489 / 40320) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (263 / 6720) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(12241 / 80640), (12241 / 80640), (22133 / 120960), (13183 / 60480), (12241 / 80640), (8591 / 40320), (13183 / 60480)]
  let R : Fin 7 → ℝ := ![(32243 / 120960), (22133 / 120960), (13183 / 60480), (32243 / 120960), (8591 / 40320), (13183 / 60480), (32243 / 120960)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (32243 / 120960) - P (12241 / 80640)) ≤ 3 * (19297 / 725760) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (12241 / 80640)) (T := (32243 / 120960))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (12241 / 80640)) (R := (32243 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (22133 / 120960)) (R := (13183 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (13183 / 60480)) (R := (32243 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (12241 / 80640)) (R := (8591 / 40320))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (8591 / 40320)) (R := (13183 / 60480))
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
theorem stepThreeLeaf15 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (5107 / 13440) ≤ s) (_hsu : s ≤ (853 / 2240))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (263 / 20160))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (251 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (263 / 20160) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (251 / 6720) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (263 / 6720) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(6137 / 40320), (6137 / 40320), (11069 / 60480), (55 / 252), (6137 / 40320), (269 / 1260), (55 / 252)]
  let R : Fin 7 → ℝ := ![(16199 / 60480), (11069 / 60480), (55 / 252), (16199 / 60480), (269 / 1260), (55 / 252), (16199 / 60480)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (16199 / 60480) - P (6137 / 40320)) ≤ 3 * (1945 / 72576) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (6137 / 40320)) (T := (16199 / 60480))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (6137 / 40320)) (R := (16199 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (11069 / 60480)) (R := (55 / 252))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (55 / 252)) (R := (16199 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (6137 / 40320)) (R := (269 / 1260))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (269 / 1260)) (R := (55 / 252))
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
