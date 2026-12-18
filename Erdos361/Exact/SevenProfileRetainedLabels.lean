module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.OrderEightConductor
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A short tail of multiples of seven or eight at the cutoff 3/10 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Two distinct nonzero residues together with zero reach every target
modulo seven in three steps. -/
private theorem seven_triple (b x y : ZMod 7) (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    ∃ i ∈ ({0, x, y} : Finset (ZMod 7)), ∃ j ∈ ({0, x, y} : Finset (ZMod 7)),
      ∃ k ∈ ({0, x, y} : Finset (ZMod 7)), i + j + k = b := by
  revert b x y
  decide +kernel

/-- The short tail forbids three positive-mass labels adding to the target. -/
private theorem seven_unique_label {b : ZMod 7} {μ lam : ZMod 7 → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S (3 / 10) 7 μ lam)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = b) (ht : LabelTail U S 7 0 (1 / 25))
    {x y : ZMod 7} (hx : x ≠ 0) (hy : y ≠ 0) (hxμ : 0 < μ x) (hyμ : 0 < μ y) :
    x = y := by
  by_contra hne
  obtain ⟨i, hi, j, hj, k, hk, hsum⟩ := seven_triple b x y hx hy hne
  have hzero := (le_max_right _ _).trans
    (labelTail_lowerWidth hP.le_atTop hL (by decide) (by norm_num) ht)
  have hpos (r : ZMod 7) (hr : r ∈ ({0, x, y} : Finset (ZMod 7))) : 0 < μ r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · linarith only [hzero]
    · exact hxμ
    · exact hyμ
  have hword := labelTailRow hP hL (by norm_num) (by decide) hb ![i, j, k]
    (by
      intro t
      fin_cases t
      · exact hpos i hi
      · exact hpos j hj
      · exact hpos k hk)
    (by norm_num : (0 : ℝ) ≤ 1 / 25)
    (by simpa [Fin.sum_univ_succ, ← add_assoc, hsum] using ht)
  norm_num [Fin.sum_univ_succ] at hword
  linarith only [hword, hpos i hi, hpos j hj, hpos k hk]

/-- Reflect sums of a repeated nonzero label into missing multiples.
If the zero label has any positive deficit, the total is strictly below
the required mass. -/
private theorem seven_label_deficit {b : ZMod 7} {μ lam : ZMod 7 → ℝ}
    (hP : StandingProfile U S P a) (ha : 0 ≤ a) (hL : LabelProfile U S (3 / 10) 7 μ lam)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = b) (ht : LabelTail U S 7 0 (1 / 25))
    (hzero : μ 0 < 3 / 10) {r : ZMod 7} (hr : r ≠ 0) (hμ : 0 < μ r) :
    μ 0 + μ r < 13 / 30 := by
  have hb₀ : b ≠ 0 := by
    rintro rfl
    linarith only [one_le_of_labelTail_target hP hb ht]
  have hreach : ∀ b r : ZMod 7, b ≠ 0 → r ≠ 0 →
      ∃ h : Fin 7, 1 ≤ h.val ∧ h.val • r = b := by decide +kernel
  obtain ⟨h, hh, hhit⟩ := hreach b r hb₀ hr
  have hc : LabelCost U S 7 (b - ∑ _ : Fin h.val, r) 0 := by
    simpa [hhit] using labelCost_zero (l := U) (S := S) 7
  have hdef := labelDeficitRow Shared.sumsetGrowth hP hL (by norm_num) (by decide)
    hb hh (fun _ => r) (fun _ => hμ) (by norm_num) hc ht
  have hu : μ r ≤ 3 / 10 := (labelMass_le_width (by decide) hP (by norm_num) hL r).trans
    (max_le (by norm_num) (sub_le_self _ ha))
  have hh₁ : (1 : ℝ) ≤ h.val := by exact_mod_cast hh
  have hh₆ : (h.val : ℝ) ≤ 6 := by exact_mod_cast (show h.val ≤ 6 by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_zero, max_eq_left (by norm_num : (1 / 25 : ℝ) - 3 / 10 ≤ 0)] at hdef
  rcases le_total ((h.val : ℝ) * (3 / 10) - 1) 0 with hsmall | hlarge
  · rw [max_eq_left hsmall] at hdef
    linarith only [hdef, mul_le_mul_of_nonneg_right hh₁ hμ.le]
  · rw [max_eq_right hlarge] at hdef
    linarith only [hdef, hzero, mul_le_mul_of_nonneg_right hh₆ (sub_nonneg.mpr hu)]

/-- A tail of multiples of seven or eight is incompatible with a
competitive prefix unless the multiples of seven have full mass. -/
theorem seven_retained_labels {d : ℕ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hd : ∀ᶠ n in U, 60 ∣ n) (hm : 13 / 210 ≤ P (3 / 10))
    (h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S (3 / 10) 7 μ lam → μ 0 < 3 / 10)
    (he : d = 7 ∨ d = 8) (ht : LabelTail U S d 0 (1 / 25)) : False := by
  rcases he with rfl | rfl
  · obtain ⟨b, hb⟩ := eventually_targetLabel U 7
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 3 / 10) (by norm_num) 7
    have hzero := h7 μ lam hL
    have hmass := sum_labelMass hP.toIsProfile hL
    norm_num at hmass
    have hex : ∃ r, r ≠ 0 ∧ 0 < μ r := by
      by_contra! hn
      have hsum := Finset.sum_eq_single_of_mem (0 : ZMod 7) (Finset.mem_univ 0)
        (f := μ) (fun r _ hr => le_antisymm (hn r hr) (labelMass_nonneg hL r))
      linarith only [hsum, hmass, hm, hzero]
    obtain ⟨r, hr, hμ⟩ := hex
    have hsum : μ 0 + μ r = ∑ i, μ i := by
      rw [← Finset.sum_pair (show (0 : ZMod 7) ≠ r from Ne.symm hr)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      apply le_antisymm _ (labelMass_nonneg hL i)
      exact le_of_not_gt (fun h => hi.2 (seven_unique_label hP hL hb ht hi.1 hr h hμ))
    have hdef := seven_label_deficit hP ha hL hb ht hzero hr hμ
    linarith only [hsum, hmass, hdef, hm]
  · obtain ⟨b, hb⟩ := eventually_targetLabel U 8
    have hb₀ : b ≠ 0 := by
      rintro rfl
      linarith only [one_le_of_labelTail_target hP hb ht]
    have hbcast : (b.cast : ZMod 4) = 0 := by
      obtain ⟨n, hbn, hdn⟩ := (hb.and hd).exists
      rw [← hbn, ZMod.cast_natCast (by decide : 4 ∣ 8)]
      exact (ZMod.natCast_eq_zero_iff n 4).mpr ((by decide : 4 ∣ 60).trans hdn)
    have hcases : ∀ u : ZMod 8, u ≠ 0 → (u.cast : ZMod 4) = 0 → u = 4 := by
      decide +kernel
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 3 / 10) (by norm_num) 8
    have hb₄ := hb.mono fun _ hn => hn.trans (hcases b hb₀ hbcast)
    have h := profile_le_of_orderEightConductor Shared.sumsetGrowth hP hL (by norm_num) hb₄
      (by norm_num) (by norm_num) (by norm_num) ht
    linarith only [hm, h]

end Erdos361.Reciprocal
