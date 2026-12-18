module

public import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.Certificates.Row3Caps.Cover
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict layer counts at the order-ten switch

Every segment has at least one allowed label. In the first segment
of positive length the lower endpoint can be increased strictly
without losing any mass.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row3
open Certificates.Row3Caps (Seg SegHolds ChainHolds segCount delta beta supports last gap caps_chain
  val_delta val_beta6 val_beta7 val_beta8 val_beta9)

private theorem seg_count_pos {h e j : ℕ} (hj : 1 ≤ j) (hrank : h * j + 2 ≤ e + h)
    (s : Seg) : 0 < segCount h e j s := by
  have hmul : h * j = h * (j - 1) + h := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hj]
  have hmin := Nat.mul_le_mul_right (j - 1) (min_le_right s.r h)
  unfold segCount
  split
  · exact hj
  · change 0 < e - (min s.r h * (j - 1) + 1)
    omega
  · change 0 < e - min s.r h * (j - 1)
    omega

/-- A power-cap violation at equality must lie in a support case or
have arity six and order greater than 45. -/
theorem ten_mid_support_index {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} {h : ℕ} (hP : StandingProfile U S P a) (ha : 1 / 25 < a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hm : P (67 / 220) = 3 / 55) (hh₀ : 6 ≤ h) (hh₁ : h ≤ 9)
    (hbudget : h * t ≤ 1 + Y) (hviol : ((beta h).val : ℝ) * Y < windowMass P Y t) :
    ∃ (e : ℕ) (T : ℕ → ℕ) (b w : ZMod e) (B : Finset (ZMod e)), 0 < e ∧ ¬ e ∣ 60060 ∧
      ((e, B.card) ∈ supports h ∨ h = 6 ∧ 45 < e) ∧
      (e : ℝ) * (beta h).val < B.card ∧ h * B.card + 2 ≤ e + h ∧
      (Even h → e % 2 = 1 → h * B.card + 3 ≤ e + h) ∧
      (Even h → e % 2 = 0 → h * B.card + 4 ≤ e + h) ∧
      (0 : ZMod e) ∈ B ∧ w ∈ B ∧ b ∉ h • B ∧
      (∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1)) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 ((1 + Y) / h)) ∧
      Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
        (𝓝 (windowMass P Y ((1 + Y) / h))) ∧
      ((beta h).val : ℝ) * Y < windowMass P Y ((1 + Y) / h) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
        (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B ∧
        ∀ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ windowHoles (S n) (y n) e (T n) w := by
  classical
  have hh : 1 ≤ h := by omega
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hβ1 : 1 ≤ (h : ℝ) * (beta h).val := by
    interval_cases h
    · rw [val_beta6]
      norm_num
    · rw [val_beta7]
      norm_num
    · rw [val_beta8]
      norm_num
    · rw [val_beta9]
      norm_num
  -- The violation holds at `t = (1 + Y)/h`, since the window mass is monotone.
  have hle : t ≤ (1 + Y) / h := by
    rw [le_div_iff₀ hh']
    linarith
  have hviol' : ((beta h).val : ℝ) * Y < windowMass P Y ((1 + Y) / h) :=
    hviol.trans_le ((windowMassBounds U S P y Y hP.toIsProfile hy).1 hle)
  obtain ⟨e, T, b, w, B, he0, hdvd, hβ, hrank, hodd, heven, h0B, hwB, hbB, hgrow, hT, hz, hfix⟩ :=
    exists_powerIndex hP hy h60060 hh hβ1 (div_nonneg (by linarith) hh'.le)
      (mul_div_cancel₀ (1 + Y) hh'.ne').le hviol'
  refine ⟨e, T, b, w, B, he0, hdvd, ?_, hβ, hrank, hodd, heven, h0B, hwB, hbB, hgrow, hT, hz,
    hviol', hfix⟩
  have : NeZero e := ⟨he0.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  by_contra hsupp
  push Not at hsupp
  obtain ⟨hsupp, h6⟩ := hsupp
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0B⟩
  -- Outside the support cases the order is at most `last h`.
  have hlast : e ≤ last h := by
    have hr : (h : ℝ) * B.card + 2 ≤ e + h := by exact_mod_cast hrank
    interval_cases h
    · exact h6 rfl
    · show e ≤ 138
      rw [val_beta7] at hβ
      push_cast at hβ
      by_contra hc
      have : (139 : ℝ) ≤ e := by exact_mod_cast (not_le.mp hc)
      push_cast at hr
      linarith
    · show e ≤ 124
      have h3 : 8 * B.card + 3 ≤ e + 8 := by
        rcases Nat.mod_two_eq_zero_or_one e with he2 | he2
        · have := heven ⟨4, rfl⟩ he2
          omega
        · exact hodd ⟨4, rfl⟩ he2
      have h3' : (8 : ℝ) * B.card + 3 ≤ e + 8 := by exact_mod_cast h3
      rw [val_beta8] at hβ
      push_cast at hβ
      by_contra hc
      have : (125 : ℝ) ≤ e := by exact_mod_cast (not_le.mp hc)
      linarith
    · show e ≤ 199
      rw [val_beta9] at hβ
      push_cast at hβ
      by_contra hc
      have : (200 : ℝ) ≤ e := by exact_mod_cast (not_le.mp hc)
      push_cast at hr
      linarith
  have hβq : (e : ℚ) * (beta h).val < B.card :=
    (Rat.cast_lt (K := ℝ)).mp (by push_cast; exact hβ)
  obtain ⟨chain, hchain⟩ :=
    caps_chain hh₀ hh₁ hlast hdvd hβq hj (rank_gap hj hrank hodd heven) hsupp
  -- The budget becomes strict as soon as the left endpoint increases.
  have key : ∀ (segs : List Seg) (prev total : ℚ), 1 / 25 ≤ prev → P prev * e ≤ total →
      (1 / 25 < prev → P prev * e < total) → ChainHolds h e B.card prev total segs → False := by
    intro segs
    induction segs with
    | nil =>
      intro prev total _ _ hstrict hc
      obtain ⟨rfl, htot⟩ := hc
      have htot' := (Rat.cast_le (K := ℝ)).mpr htot
      have hlt := hstrict (by norm_num)
      push_cast at htot' hlt
      rw [hm] at hlt
      linarith
    | cons s rest ih =>
      intro prev total hprev hPt hstrict hc
      obtain ⟨hs, hrest⟩ := hc
      have hseg := capSegment_le hP hY hh hβ hviol' h0B hwB hgrow hT hz hy.tendsto hfix hprev hs
      have hle : prev ≤ s.top.val := hs.1
      refine ih s.top.val _ (hprev.trans hle) ?_ ?_ hrest
      · push_cast
        linarith
      intro htop
      push_cast
      rcases hprev.eq_or_lt with hprev | hprev
      · subst prev
        have htop' := (Rat.cast_lt (K := ℝ)).mpr htop
        push_cast at htop' hPt ⊢
        obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_min ha htop')
        have hqa := (lt_min_iff.mp hq').1
        have hqs := (lt_min_iff.mp hq').2
        have hq₀ : 1 / 25 ≤ q := (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hq.le)
        have hsq : SegHolds h e B.card q s :=
          ⟨(Rat.cast_le (K := ℝ)).mp hqs.le, hs.2⟩
        have htrim := capSegment_le hP hY hh hβ hviol' h0B hwB hgrow hT hz hy.tendsto hfix hq₀ hsq
        rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ hqa.le] at htrim
        rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ha.le] at hPt
        have hpos : (0 : ℝ) < segCount h e B.card s := by exact_mod_cast seg_count_pos hj hrank s
        linarith only [htrim, hPt, mul_lt_mul_of_pos_left hq hpos]
      · linarith only [hseg, hstrict hprev]
  have hzero : P (1 / 25) = 0 := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ha.le
  exact key chain (1 / 25) 0 le_rfl (by push_cast; rw [hzero]; simp)
    (fun h => (lt_irrefl _ h).elim) hchain

end Erdos361.Reciprocal
