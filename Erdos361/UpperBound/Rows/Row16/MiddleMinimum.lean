module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A10.P8Power
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row16.R40Pair
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical inequalities for the middle-minimum range of Row 16 -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row16

/-- The five scalar consequences of profile excess in the middle-minimum range. -/
structure MiddleMinConstraints (s a p m : ℝ) : Prop where
  three_window : m ≤ 3 * a / 4
  generic_pair : m ≤ p + 4 * a / 7 + max 0 (2 * s - 1 / 2 - 3 * a / 2)
  half_pair : m ≤ p + a / 2 + max 0 (4 * s - 1 - 5 * a / 2)
  forbidden : p ≤ max 0 (max (2 * (s - a - (2 * s - 1 / 6) / 7) / 3) ((8 * s - 2) / 5) - a) +
    max 0 (s - 2 * a - 2 * ((2 * s - 1 / 6) / 7))
  seventh : 1 + a < 7 * (s - 2 * a) ∨ p ≤ 2 * (s - 3 * a) / 9 ∨ p ≤ a / 7

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem siteWidth (hP : StandingProfile U S P a) (t : ℝ) : P t ≤ max 0 (t - a) := by
  rcases le_total t a with h | h
  · rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale t h]
    exact le_max_left _ _
  · have hm := Shared.profile_sub_le hP.toIsProfile h
    rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl, sub_zero] at hm
    exact hm.trans (le_max_right _ _)

private theorem middle_seventh_rank : A10.PowerRankCap 7 (2 / 9) := by
  intro n e _ C hn he hnot _ _ hrank _
  have hne : ¬ e ∣ 60 := fun h => hnot (h.trans hn)
  have he₇ : 7 ≤ e := by
    by_contra! h
    interval_cases e <;> simp_all
  have hR : (0 : ℝ) < e := by exact_mod_cast he
  apply (div_le_iff₀ hR).mpr
  by_cases he₉ : 9 ≤ e
  · have hc : (7 : ℝ) * C.card ≤ e + 5 := by
      exact_mod_cast (show 7 * C.card ≤ e + 5 by omega)
    have he' : (9 : ℝ) ≤ e := by exact_mod_cast he₉
    linarith
  · have hc : (C.card : ℝ) ≤ 1 := by exact_mod_cast (show C.card ≤ 1 by omega)
    have he' : (7 : ℝ) ≤ e := by exact_mod_cast he₇
    linarith

private theorem middle_seventh (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a)
    (ht : 0 ≤ s - 2 * a) (hbottom : s - 3 * a ≤ a) :
    1 + a < 7 * (s - 2 * a) ∨ P (s - 2 * a) ≤ 2 * (s - 3 * a) / 9 ∨ P (s - 2 * a) ≤ a / 7 := by
  rcases lt_or_ge (1 + a) (7 * (s - 2 * a)) with h | h
  · exact Or.inl h
  right
  have hW : windowMass P a (s - 2 * a) = P (s - 2 * a) := by
    unfold windowMass
    rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - 2 * a - a)
      (by linarith only [hbottom]), sub_zero]
  have hp := A10.projectedPower_window hP hS ha ht (h := 7) (by decide) (by norm_num; exact h)
    middle_seventh_rank
  rw [hW] at hp
  norm_num only [Nat.cast_ofNat] at hp
  by_cases hw : 0 ≤ s - 3 * a
  · have hc : max 0 (s - 2 * a - a) = s - 3 * a := by
      rw [show s - 2 * a - a = s - 3 * a by ring, max_eq_right hw]
    rw [hc] at hp
    apply le_max_iff.mp
    refine hp.trans (max_le ?_ ?_)
    · exact (min_le_left _ _).trans (le_max_right _ _)
    · have hh := mul_le_mul_of_nonneg_left (min_le_right a (s - 3 * a)) (by norm_num : (0 : ℝ) ≤ 2 / 9)
      exact (show _ ≤ 2 * (s - 3 * a) / 9 by linarith).trans (le_max_left _ _)
  · right
    have hp₀ := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - 2 * a) (by linarith)
    rw [hp₀]
    linarith

private theorem closed_gap (hP : StandingProfile U S P a) {L H : ℝ} (hLH : L < H)
    (hgap : ∀ z w : ℝ, L < z → z < H → L < w → w < H → P z = P w) : P L = P H := by
  apply le_antisymm (Shared.profile_monotone hP.toIsProfile hLH.le)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := min (δ / 2) ((H - L) / 3)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε₁ : ε ≤ δ / 2 := min_le_left _ _
  have hε₂ : ε ≤ (H - L) / 3 := min_le_right _ _
  have hconst := hgap (L + ε) (H - ε) (by linarith) (by linarith) (by linarith) (by linarith)
  have hlow := Shared.profile_sub_le hP.toIsProfile (show L ≤ L + ε by linarith)
  have hhigh := Shared.profile_sub_le hP.toIsProfile (show H - ε ≤ H by linarith)
  linarith

private theorem middle_forbidden (hP : StandingProfile U S P a) (hs₀ : 8 / 27 ≤ s)
    (hex : (2 * s - 1 / 6) / 7 < P s)
    (hHalf : ∀ {y : ℕ → ℕ} {Y u v : ℝ}, IsActualPeriod U S y Y →
      0 ≤ u → u ≤ v → v ≤ s → 2 * (u + v) ≤ 1 + Y → u + v - 3 * Y / 2 ≤ 1 - 2 * s →
      windowMass P Y u + windowMass P Y v ≤ Y / 2) :
    P (s - 2 * a) ≤ max 0 (max (2 * (s - a - (2 * s - 1 / 6) / 7) / 3) ((8 * s - 2) / 5) - a) +
      max 0 (s - 2 * a - 2 * ((2 * s - 1 / 6) / 7)) := by
  let R := (2 * s - 1 / 6) / 7
  let I := max (2 * (s - a - R) / 3) ((8 * s - 2) / 5)
  let t := s - 2 * a
  change P t ≤ max 0 (I - a) + max 0 (t - 2 * R)
  have hexc : ∀ (y : ℕ → ℕ) (Y : ℝ), I < Y → Y < 2 * R → (∀ᶠ n in U, y n ∈ S n) →
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y) → ∀ᶠ n in U, n ∈ S n := by
    intro y Y hlo hhi hmem hlim
    have hI₁ : 2 * (s - a - R) / 3 ≤ I := le_max_left _ _
    have hI₂ : (8 * s - 2) / 5 ≤ I := le_max_right _ _
    have hY : 0 < Y := by linarith only [hI₂, hlo, hs₀]
    have hYs : Y ≤ s := by dsimp [R] at hhi; linarith only [hhi, hs₀]
    have h := hHalf (u := s - Y) (v := s) ⟨hmem, hlim, hY⟩
      (by linarith only [hYs]) (by linarith only [hY]) le_rfl
      (by linarith only [hI₂, hlo, hs₀]) (by linarith only [hI₂, hlo])
    have hp := siteWidth hP (s - 2 * Y)
    have hm : P s ≤ Y / 2 + max 0 (s - 2 * Y - a) := by
      unfold windowMass at h
      rw [show s - Y - Y = s - 2 * Y by ring] at h
      linarith only [h, hp]
    have hb : Y / 2 + max 0 (s - 2 * Y - a) ≤ R := by
      rw [add_max]
      exact max_le (by linarith only [hhi]) (by linarith only [hI₁, hlo])
    exact (hex.not_ge (hm.trans hb)).elim
  have hstart := siteWidth hP I
  by_cases ht : t ≤ I
  · exact ((Shared.profile_monotone hP.toIsProfile ht).trans hstart).trans
      (le_add_of_nonneg_right (le_max_left _ _))
  by_cases hI : I < 2 * R
  · have hgap := (Shared.exclusion U S P I (2 * R) hP.toIsProfile hP.omits hexc).2
    have heq := closed_gap hP hI hgap
    rcases le_total t (2 * R) with h | h
    · have hmono := Shared.profile_monotone hP.toIsProfile h
      rw [← heq] at hmono
      exact (hmono.trans hstart).trans (le_add_of_nonneg_right (le_max_left _ _))
    · have hsub := Shared.profile_sub_le hP.toIsProfile h
      rw [← heq] at hsub
      linarith only [hsub, hstart, le_max_right 0 (t - 2 * R)]
  · have hsub := Shared.profile_sub_le hP.toIsProfile (le_of_not_ge ht)
    linarith only [hsub, hstart, le_of_not_gt hI, le_max_right 0 (t - 2 * R)]

/-- The three-window count, both trimmed pair counts, actual-period exclusion and
seventh-power rank yield the scalar constraints for the middle-minimum range. -/
theorem middle_minimum_constraints (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : 17 / 200 ≤ a) (ha₁ : a ≤ 2 * ((2 * s - 1 / 6) / 7))
    (hex : (2 * s - 1 / 6) / 7 < P s)
    (hHalf : ∀ {y : ℕ → ℕ} {Y u v : ℝ}, IsActualPeriod U S y Y →
      0 ≤ u → u ≤ v → v ≤ s → 2 * (u + v) ≤ 1 + Y → u + v - 3 * Y / 2 ≤ 1 - 2 * s →
      windowMass P Y u + windowMass P Y v ≤ Y / 2) :
    MiddleMinConstraints s a (P (s - 2 * a)) (P s) := by
  have ha : 0 < a := by linarith
  have ht : 0 ≤ s - 2 * a := by linarith only [hs₀, hs₁, ha₁]
  have hbottom : s - 3 * a ≤ a := by linarith only [hs₁, ha₀]
  have hperiod := leastPositive_actualPeriod hP ha
  have hW := (Shared.windowMassBounds U S P _ a hP.toIsProfile hperiod).2.1
  have h60 := hS.mono fun _ hn => hn.1
  have hbud : 4 * s - 1 ≤ 7 * a / 2 := by linarith only [hs₁, ha₀]
  have htel : windowMass P a s + windowMass P a (s - a) = P s - P (s - 2 * a) := by
    unfold windowMass
    rw [show s - a - a = s - 2 * a by ring]
    ring
  constructor
  · have hout := hHalf (u := s - 2 * a) (v := s) hperiod ht (by linarith) le_rfl
      (by linarith only [hbud, ha]) (by linarith only [hbud])
    have hmid := hHalf (u := s - a) (v := s - a) hperiod (by linarith) le_rfl (by linarith)
      (by linarith only [hbud, ha]) (by linarith only [hbud])
    have hz : P (s - 2 * a - a) = 0 :=
      Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)
    unfold windowMass at hout hmid
    rw [hz] at hout
    rw [show s - a - a = s - 2 * a by ring] at hmid
    linarith
  · let G := max 0 (2 * s - 1 / 2 - 3 * a / 2)
    have hG₀ : 0 ≤ G := le_max_left _ _
    have hG₁ : G ≤ a := max_le ha.le (by linarith only [hbud, ha])
    have hG₂ : 2 * s - 1 / 2 - 3 * a / 2 ≤ G := le_max_right _ _
    have hpair := r40_pair_window (h := 2) (u := s - a) (v := s - G) hP hperiod h60
      (by decide) (by decide) (by linarith) (by linarith only [hG₁]) (by norm_num; linarith only [hG₂])
    have hloss := hW (s - G) s (by linarith only [hG₀])
    norm_num [pairRate, pairRateFraction] at hpair
    change P s ≤ P (s - 2 * a) + 4 * a / 7 + G
    linarith only [hpair, hloss, htel]
  · let L := max 0 (4 * s - 1 - 5 * a / 2)
    have hL₀ : 0 ≤ L := le_max_left _ _
    have hL₁ : L ≤ a := max_le ha.le (by linarith only [hbud])
    have hL₂ : 4 * s - 1 - 5 * a / 2 ≤ L := le_max_right _ _
    have hL₃ : 2 * s - 1 / 2 - 3 * a / 2 ≤ L := by linarith only [hL₀, hL₂, ha]
    have hpair := hHalf (u := s - a) (v := s - L) hperiod (by linarith)
      (by linarith only [hL₁]) (by linarith only [hL₀])
      (by linarith only [hL₃]) (by linarith only [hL₂])
    have hloss := hW (s - L) s (by linarith only [hL₀])
    change P s ≤ P (s - 2 * a) + a / 2 + L
    linarith only [hpair, hloss, htel]
  · exact middle_forbidden hP hs₀ hex hHalf
  · exact middle_seventh hP hS ha ht hbottom

end Erdos361.Row16
