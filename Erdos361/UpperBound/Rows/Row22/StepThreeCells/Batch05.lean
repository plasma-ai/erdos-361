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
theorem stepThreeLeaf40 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (5107 / 13440) ≤ s) (_hsu : s ≤ (853 / 2240))
    (_hal : (247 / 2160) ≤ a) (_hau : a ≤ (31 / 270))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (263 / 20160))
    (_hwl : (263 / 6720) ≤ w) (_hwu : w ≤ (439 / 10080)) : False := by
  have hpL : (359 / 30240) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, _hau]
  have hpR : p ≤ (761 / 60480) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (263 / 6720) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (761 / 20160) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  linarith only [hwL, hwR]

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf41 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (5107 / 13440))
    (_hal : (41 / 360) ≤ a) (_hau : a ≤ (31 / 270))
    (_hpl : (263 / 20160) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (263 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, _hau]
  have hpR : p ≤ (103 / 8064) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  linarith only [hpL, hpR]

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf42 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (5107 / 13440) ≤ s) (_hsu : s ≤ (853 / 2240))
    (_hal : (41 / 360) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (263 / 20160) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (263 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (263 / 20160) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (263 / 6720) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (263 / 6720) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(18187 / 120960), (18187 / 120960), (727 / 4032), (59 / 270), (18187 / 120960), (23 / 108), (59 / 270)]
  let R : Fin 7 → ℝ := ![(5381 / 20160), (727 / 4032), (59 / 270), (5381 / 20160), (23 / 108), (59 / 270), (5381 / 20160)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (5381 / 20160) - P (18187 / 120960)) ≤ 3 * (117 / 4480) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (18187 / 120960)) (T := (5381 / 20160))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (18187 / 120960)) (R := (5381 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (727 / 4032)) (R := (59 / 270))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (59 / 270)) (R := (5381 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (18187 / 120960)) (R := (23 / 108))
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
theorem stepThreeLeaf43 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (91 / 240) ≤ s) (_hsu : s ≤ (5107 / 13440))
    (_hal : (41 / 360) ≤ a) (_hau : a ≤ (31 / 270))
    (_hpl : (263 / 20160) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (263 / 6720) ≤ w) (_hwu : w ≤ (439 / 10080)) : False := by
  have hpL : (263 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, _hau]
  have hpR : p ≤ (103 / 8064) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  linarith only [hpL, hpR]

set_option maxHeartbeats 8000000 in
theorem stepThreeLeaf44 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (5107 / 13440) ≤ s) (_hsu : s ≤ (853 / 2240))
    (_hal : (41 / 360) ≤ a) (hau : a ≤ (31 / 270))
    (_hpl : (263 / 20160) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (263 / 6720) ≤ w) (_hwu : w ≤ (439 / 10080)) : False := by
  have hpL : (263 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (263 / 20160) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (263 / 6720) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (263 / 6720) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(18187 / 120960), (18187 / 120960), (727 / 4032), (59 / 270), (18187 / 120960), (23 / 108), (59 / 270)]
  let R : Fin 7 → ℝ := ![(5381 / 20160), (727 / 4032), (59 / 270), (5381 / 20160), (23 / 108), (59 / 270), (5381 / 20160)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (5381 / 20160) - P (18187 / 120960)) ≤ 3 * (117 / 4480) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (18187 / 120960)) (T := (5381 / 20160))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (18187 / 120960)) (R := (5381 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (727 / 4032)) (R := (59 / 270))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (59 / 270)) (R := (5381 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (18187 / 120960)) (R := (23 / 108))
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
theorem stepThreeLeaf45 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (853 / 2240) ≤ s) (_hsu : s ≤ (257 / 672))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (5 / 432) ≤ p) (_hpu : p ≤ (263 / 20160))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (439 / 10080)) : False := by
  have hpL : (257 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (263 / 20160) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (257 / 6720) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (439 / 10080) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(617 / 4032), (617 / 4032), (2203 / 12096), (6529 / 30240), (5381 / 20160), (617 / 4032), (1411 / 6720), (6529 / 30240)]
  let R : Fin 8 → ℝ := ![(8149 / 30240), (2203 / 12096), (6529 / 30240), (5381 / 20160), (8149 / 30240), (1411 / 6720), (6529 / 30240), (8149 / 30240)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (8149 / 30240) - P (617 / 4032)) ≤ 3 * (125 / 4536) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (617 / 4032)) (T := (8149 / 30240))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (617 / 4032)) (R := (8149 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (2203 / 12096)) (R := (6529 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (6529 / 30240)) (R := (5381 / 20160))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (5381 / 20160)) (R := (8149 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (617 / 4032)) (R := (1411 / 6720))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (1411 / 6720)) (R := (6529 / 30240))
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
theorem stepThreeLeaf46 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (853 / 2240) ≤ s) (_hsu : s ≤ (257 / 672))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (263 / 20160) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (5 / 144) ≤ w) (_hwu : w ≤ (263 / 6720)) : False := by
  have hpL : (263 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (263 / 20160) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (263 / 6720) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (263 / 6720) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 7 → Fin 3 := ![0, 1, 1, 1, 2, 2, 2]
  let L : Fin 7 → ℝ := ![(617 / 4032), (617 / 4032), (10961 / 60480), (79 / 360), (617 / 4032), (31 / 144), (79 / 360)]
  let R : Fin 7 → ℝ := ![(8149 / 30240), (10961 / 60480), (79 / 360), (8149 / 30240), (31 / 144), (79 / 360), (8149 / 30240)]
  let excluded : Fin 7 → Bool := ![true, false, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 7) :=
    ![[0], [1, 2, 3], [4, 5, 6]]
  have hsh : 3 * (P (8149 / 30240) - P (617 / 4032)) ≤ 3 * (169 / 6480) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (617 / 4032)) (T := (8149 / 30240))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (617 / 4032)) (R := (8149 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (10961 / 60480)) (R := (79 / 360))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (79 / 360)) (R := (8149 / 30240))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (617 / 4032)) (R := (31 / 144))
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
theorem stepThreeLeaf47 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p w : ℝ} {ρ : ZMod 3} (H : StepThreeContext U S P a s p w ρ)
    (_hsl : (853 / 2240) ≤ s) (_hsu : s ≤ (5129 / 13440))
    (_hal : (61 / 540) ≤ a) (hau : a ≤ (41 / 360))
    (_hpl : (263 / 20160) ≤ p) (_hpu : p ≤ (439 / 30240))
    (_hwl : (263 / 6720) ≤ w) (_hwu : w ≤ (439 / 10080)) : False := by
  have hpL : (263 / 20160) ≤ p := by linarith only [_hpl, H.mass_lower, _hsl, hau]
  have hpR : p ≤ (1723 / 120960) := by
    linarith only [_hpu, _hwu, H.span_lower, H.span_cutoff, _hsu, _hal]
  have hwL : (263 / 6720) ≤ w := by linarith only [_hwl, H.span_lower, hpL]
  have hwR : w ≤ (1723 / 40320) := by
    linarith only [_hwu, H.span_cutoff, H.span_upper, _hsu, _hal, hpR]
  let c : Fin 8 → Fin 3 := ![0, 1, 1, 1, 1, 2, 2, 2]
  let L : Fin 8 → ℝ := ![(617 / 4032), (617 / 4032), (10961 / 60480), (13127 / 60480), (10831 / 40320), (617 / 4032), (569 / 2688), (13127 / 60480)]
  let R : Fin 8 → ℝ := ![(32497 / 120960), (10961 / 60480), (13127 / 60480), (10831 / 40320), (32497 / 120960), (569 / 2688), (13127 / 60480), (32497 / 120960)]
  let excluded : Fin 8 → Bool := ![true, false, true, true, true, true, true, false]
  let chains : Fin 3 → List (Fin 8) :=
    ![[0], [1, 2, 3, 4], [5, 6, 7]]
  have hsh : 3 * (P (32497 / 120960) - P (617 / 4032)) ≤ 3 * (1931 / 72576) := by
    have h := stepThree_shell_le H.residue H.profile.toIsProfile (t := (617 / 4032)) (T := (32497 / 120960))
      (by norm_num) (by norm_num) c L R excluded chains
      (by intro i; fin_cases i <;> norm_num [L])
      (by intro i; fin_cases i <;> norm_num [L, R])
      (by intro r; fin_cases r <;> norm_num [StepThreeChain, c, L, R, chains])
      (by
        intro i hi δ hδ
        fin_cases i
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 0) (h := 6) (k := 1)
              (L := (617 / 4032)) (R := (32497 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 6 (by decide)) δ hδ
        · simp [excluded] at hi
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 3) (k := 3)
              (L := (10961 / 60480)) (R := (13127 / 60480))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 3 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 4) (k := 2)
              (L := (13127 / 60480)) (R := (10831 / 40320))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 4 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 1) (h := 5) (k := 1)
              (L := (10831 / 40320)) (R := (32497 / 120960))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 5) (k := 2)
              (L := (617 / 4032)) (R := (569 / 2688))
              H.profile H.divisible (by linarith only [_hal]) H.span_lower (by decide) (by decide)
              (by norm_num; linarith only [_hal, hwL, hpL])
              (by norm_num; linarith only [hau, hwR, hpL])
              (H.fill 5 (by decide)) δ hδ
        · simpa [c, L, R] using
            stepThree_shadow_trim (c := 2) (h := 3) (k := 3)
              (L := (569 / 2688)) (R := (13127 / 60480))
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
