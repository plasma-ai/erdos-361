module

public import Erdos361.Exact.SevenEarlyData
import all Erdos361.Exact.SevenProfileRetainedLabels
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.OrderEightConductor
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two possible conductors of a retained prefix below eight twenty-sevenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s H : ℝ}

/-- A conductor below the complement of three prefix terms leaves
at most one nonzero class of positive mass modulo seven. -/
private theorem seven_early_single (D : SevenEarlyData U S P a s)
    (hH : 0 ≤ H) (hH' : H < 1 - 3 * s) (ht : LabelTail U S 7 0 H)
    {μ lam : ZMod 7 → ℝ} (hL : LabelProfile U S s 7 μ lam)
    {b : ZMod 7} (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = b)
    {x y : ZMod 7} (hx : x ≠ 0) (hy : y ≠ 0) (hxμ : 0 < μ x) (hyμ : 0 < μ y) :
    x = y := by
  by_contra hne
  obtain ⟨i, hi, j, hj, k, hk, hsum⟩ := seven_triple b x y hx hy hne
  have hzero := (le_max_right _ _).trans
    (labelTail_lowerWidth D.hP.le_atTop hL (by decide) hH ht)
  have hpos (r : ZMod 7) (hr : r ∈ ({0, x, y} : Finset (ZMod 7))) : 0 < μ r := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · linarith only [D.hl, hH', hzero]
    · exact hxμ
    · exact hyμ
  have hword := labelTailRow D.hP hL (by linarith only [D.hl]) (by decide) hb ![i, j, k]
    (by
      intro t
      fin_cases t
      · exact hpos i hi
      · exact hpos j hj
      · exact hpos k hk)
    hH (by simpa [Fin.sum_univ_succ, ← add_assoc, hsum] using ht)
  norm_num [Fin.sum_univ_succ] at hword
  linarith only [hword, hH', hpos i hi, hpos j hj, hpos k hk]

/-- At modulus seven, repetition bounds the other class strictly
when some multiples are missing. At modulus eight the conductor
bound is strictly below the order-seven ramp. -/
theorem seven_early_mod (D : SevenEarlyData U S P a s) {d : ℕ}
    (hd : d = 7 ∨ d = 8) (hH : 0 ≤ H) (hH' : H < 1 - 3 * s)
    (ht : LabelTail U S d 0 H) : False := by
  have hs : 0 ≤ s := by linarith only [D.hl]
  have hHs : H ≤ s := by linarith only [hH', D.hl]
  rcases hd with rfl | rfl
  · obtain ⟨b, hb⟩ := eventually_targetLabel U 7
    have hb₀ : b ≠ 0 := by
      rintro rfl
      linarith only [hs, hH', one_le_of_labelTail_target D.hP hb ht]
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs 7
    have hzero := D.h7 μ lam hL
    have hmass := sum_labelMass D.hP.toIsProfile hL
    norm_num at hmass
    have hex : ∃ r, r ≠ 0 ∧ 0 < μ r := by
      by_contra! hn
      have hsum := Finset.sum_eq_single_of_mem (0 : ZMod 7) (Finset.mem_univ 0)
        (f := μ) (fun r _ hr => le_antisymm (hn r hr) (labelMass_nonneg hL r))
      linarith only [hsum, hmass, D.hm, hzero, D.hl]
    obtain ⟨r, hr, hμ⟩ := hex
    have hsum : μ 0 + μ r = ∑ i, μ i := by
      rw [← Finset.sum_pair (show (0 : ZMod 7) ≠ r from Ne.symm hr)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      apply le_antisymm _ (labelMass_nonneg hL i)
      exact le_of_not_gt (fun h => hi.2 (seven_early_single D hH hH' ht hL hb hi.1 hr h hμ))
    have hreach : ∀ b r : ZMod 7, b ≠ 0 → r ≠ 0 →
        ∃ h : Fin 7, 1 ≤ h.val ∧ h.val • r = b := by decide +kernel
    obtain ⟨h, hh, hhit⟩ := hreach b r hb₀ hr
    have hc : LabelCost U S 7 (b - ∑ _ : Fin h.val, r) 0 := by
      simpa [hhit] using labelCost_zero (l := U) (S := S) 7
    have hdef := labelDeficitRow Shared.sumsetGrowth D.hP hL hs (by decide)
      hb hh (fun _ => r) (fun _ => hμ) (by norm_num) hc ht
    have hu : μ r ≤ s := (labelMass_le_width (by decide) D.hP hs hL r).trans
      (max_le hs (sub_le_self _ D.ha))
    have hh₁ : (1 : ℝ) ≤ h.val := by exact_mod_cast hh
    have hh₆ : (h.val : ℝ) ≤ 6 := by exact_mod_cast (show h.val ≤ 6 by omega)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      add_zero, max_eq_left (sub_nonpos.mpr hHs)] at hdef
    rcases le_total ((h.val : ℝ) * s - 1) 0 with hsmall | hlarge
    · rw [max_eq_left hsmall] at hdef
      linarith only [hdef, hsum, hmass, D.hm, D.hl, mul_le_mul_of_nonneg_right hh₁ hμ.le]
    · rw [max_eq_right hlarge] at hdef
      linarith only [hdef, hsum, hmass, D.hm, hzero, mul_le_mul_of_nonneg_right hh₆ (sub_nonneg.mpr hu)]
  · obtain ⟨b, hb⟩ := eventually_targetLabel U 8
    have hb₀ : b ≠ 0 := by
      rintro rfl
      linarith only [hs, hH', one_le_of_labelTail_target D.hP hb ht]
    have hbcast : (b.cast : ZMod 4) = 0 := by
      obtain ⟨n, hbn, hdn⟩ := (hb.and D.hd).exists
      rw [← hbn, ZMod.cast_natCast (by decide : 4 ∣ 8)]
      exact (ZMod.natCast_eq_zero_iff n 4).mpr ((by decide : 4 ∣ 60).trans hdn)
    have hcases : ∀ u : ZMod 8, u ≠ 0 → (u.cast : ZMod 4) = 0 → u = 4 := by
      decide +kernel
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs 8
    have hb₄ := hb.mono fun _ hn => hn.trans (hcases b hb₀ hbcast)
    have h := profile_le_of_orderEightConductor Shared.sumsetGrowth D.hP hL
      (by linarith only [D.hl]) hb₄ hH hHs (by linarith) ht
    linarith only [D.hm, D.hu, h]

end Erdos361.Reciprocal
