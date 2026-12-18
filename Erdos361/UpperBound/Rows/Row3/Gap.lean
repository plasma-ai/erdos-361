module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row3Gap.Data
import Erdos361.UpperBound.Rows.Row3.GapRows
import Erdos361.UpperBound.Rows.Row3.PurePower
import Erdos361.Certificates.Row3Caps.Checker
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical witnesses for the checked Row 3 gap cells -/

@[expose] public section

open Filter

namespace Erdos361.Row3

open Shared
open Certificates.Row3Gap

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}


private theorem gap_rows_0 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell0.lo : ℝ) ≤ a) (hhi : a ≤ (cell0.hi : ℝ)) : GapRowsHold cell0 tree0 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell0_ok hlo hhi
  simp only [GapRowsHold, tree0, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨20, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell0_ok hs.1 (by decide) hbranch (i := 0) (by decide)
      rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
      norm_num [cell0, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨20, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell0_ok hs.1 (by decide) hbranch (i := 19) (by decide)
      rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
      norm_num [cell0, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨20, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell0_ok hs.1 (by decide) hbranch (i := 20) (by decide)
      rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
      norm_num [cell0, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell0_ok hs 26 12
      rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
      norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell0_ok hs 32 6
      rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
      norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell0_ok hs (p := 1) (by decide) 38 18
      rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
      norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨13, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell0_ok hs.1 (by decide) hbranch (i := 0) (by decide)
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨13, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell0_ok hs.1 (by decide) hbranch (i := 13) (by decide)
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapBin_le_site hP hs.1 cell0_ok 38
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨20, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have h := gapWindow_diverging hP cell0_ok hs.1 (by decide) hbranch
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell0_ok hs 26 12
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell0_ok hs 32 6
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell0_ok hs (p := 1) (by decide) 32 31
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell0_ok hs (p := 1) (by decide) 37 26
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell0_ok hs (p := 1) (by decide) 38 20
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell0_ok hs (p := 1) (by decide) 38 25
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPrefix_lev hP h60060 cell0_ok hs 2
          (t := ⟨3914, 2920⟩) (nlo := ⟨4400, 182⟩) (nhi := ⟨70400, 2920⟩) (cap := ⟨170035, 3207257⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
          Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell0_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 8
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell0_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 14
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell0_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 19
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := gapBin_translate hP hs.1 cell0_ok (i := 9) (by decide)
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum] at h ⊢
        linarith only [h]
      · have h := gapBin_translate hP hs.1 cell0_ok (i := 10) (by decide)
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum] at h ⊢
        linarith only [h]
      · have h := gapBin_translate hP hs.1 cell0_ok (i := 11) (by decide)
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum] at h ⊢
        linarith only [h]
      · have h := gapBin_le_site hP hs.1 cell0_ok 38
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPrefix_lev hP h60060 cell0_ok hs 7
          (t := ⟨38089, 17525⟩) (nlo := ⟨4400, 182⟩) (nhi := ⟨70400, 2920⟩) (cap := ⟨20563, 140207⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
          Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨20, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have h := gapWindow_diverging hP cell0_ok hs.1 (by decide) hbranch
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell0_ok hs (p := 1) (by decide) 32 31
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell0_ok hs (p := 1) (by decide) 37 26
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell0_ok hs (p := 1) (by decide) 38 25
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPrefix_lev hP h60060 cell0_ok hs 2
          (t := ⟨3914, 2920⟩) (nlo := ⟨4400, 182⟩) (nhi := ⟨70400, 2920⟩) (cap := ⟨170035, 3207257⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
          Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell0_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 8
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell0_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 19
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨13, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
        have h := gapGrowth_doubled hP h60060 hex cell0_ok hs (p := 1) (i := 13) (j := 11) (k := 3) (by decide) (by decide +kernel) hg
        rw [rowValue_eq_terms (L := cell0) (by decide +kernel)]
        norm_num [cell0, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]

private theorem gap_rows_1 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell1.lo : ℝ) ≤ a) (hhi : a ≤ (cell1.hi : ℝ)) : GapRowsHold cell1 tree1 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell1_ok hlo hhi
  simp only [GapRowsHold, tree1, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 12) (by decide)
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapBin_le_site hP hs.1 cell1_ok 37
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell1_ok hs 19 13
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell1_ok hs 25 11
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell1_ok hs 31 5
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 31 30
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 36 25
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 37 19
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell1_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell1_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapDonor_tripled hP hclass hex cell1_ok hs (i := 0) (j := 1) (h := 3) (k := 19)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
      norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        gapSpan, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 6) (by decide)
        rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
        norm_num [cell1, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 18) (by decide)
        rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
        norm_num [cell1, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 25) (by decide)
        rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
        norm_num [cell1, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell1_ok hs 31 5
        rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
        norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
        norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 17
        rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
        norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
        rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
        norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
        have h := gapGrowth_doubled hP h60060 hex cell1_ok hs (p := 1) (i := 12) (j := 11) (k := 3) (by decide) (by decide +kernel) hg
        rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
        norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 5) (by decide)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 6) (by decide)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell1_ok (i := 11) (by decide)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 17) (by decide)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 18) (by decide)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 19) (by decide)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell1_ok 37
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_tripled hP hclass hex cell1_ok hs 31 5
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 37 18
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 16
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell1_ok hs (p := 1) (i := 12) (j := 11) (k := 3) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell1_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h := gapBin_translate hP hs.1 cell1_ok (i := 8) (by decide)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell1_ok (i := 9) (by decide)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell1_ok (i := 10) (by decide)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell1_ok (i := 11) (by decide)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell1_ok 37
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPrefix_lev hP h60060 cell1_ok hs 6
            (t := ⟨263, 121⟩) (nlo := ⟨14080, 586⟩) (nhi := ⟨4400, 182⟩) (cap := ⟨141, 975⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have h := gapWindow_diverging hP cell1_ok hs.1 (by decide) hbranch
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell1_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPrefix_lev hP h60060 cell1_ok hs 1
            (t := ⟨242, 182⟩) (nlo := ⟨14080, 586⟩) (nhi := ⟨4400, 182⟩) (cap := ⟨59, 1097⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell1_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell1_ok hs (p := 1) (i := 12) (j := 11) (k := 3) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell1) (by decide +kernel)]
          norm_num [cell1, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]

private theorem gap_rows_2 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell2.lo : ℝ) ≤ a) (hhi : a ≤ (cell2.hi : ℝ)) : GapRowsHold cell2 tree2 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell2_ok hlo hhi
  simp only [GapRowsHold, tree2, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 18) (by decide)
      rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
      norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 19) (by decide)
      rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
      norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell2_ok hs 25 11
      rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
      norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell2_ok hs 31 5
      rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
      norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 37 17
      rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
      norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨12, 2, 8⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 0) (by decide)
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨12, 2, 8⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 6) (by decide)
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨12, 2, 8⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 7) (by decide)
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨12, 2, 8⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 12) (by decide)
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapBin_le_site hP hs.1 cell2_ok 37
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have h := gapWindow_diverging hP cell2_ok hs.1 (by decide) hbranch
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell2_ok hs 25 11
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell2_ok hs 30 6
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell2_ok hs 31 5
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 36 25
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 37 19
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell2_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell2_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
        rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
        norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h := gapBin_translate hP hs.1 cell2_ok (i := 18) (by decide)
          rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
          norm_num [cell2, List.map, List.sum] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 24) (by decide)
          rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
          norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 25) (by decide)
          rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
          norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_tripled hP hclass hex cell2_ok hs 31 5
          rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
          norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 37 23
          rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
          norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell2_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11
          rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
          norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell2_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
          norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
      · constructor
        · intro r hr hchoices
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
            have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 5) (by decide)
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
              max_def] at h ⊢
            linarith only [h]
          · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
            have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 6) (by decide)
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
              max_def] at h ⊢
            linarith only [h]
          · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
            have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 7) (by decide)
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
              max_def] at h ⊢
            linarith only [h]
          · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
            have h := gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 12) (by decide)
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
              max_def] at h ⊢
            linarith only [h]
          · have h := gapBin_le_site hP hs.1 cell2_ok 37
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
            linarith only [h]
          · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
            have h := gapWindow_diverging hP cell2_ok hs.1 (by decide) hbranch
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
              at h ⊢
            linarith only [h]
          · have h := gapPair_tripled hP hclass hex cell2_ok hs 31 5
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
            linarith only [h]
          · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 31 30
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
            linarith only [h]
          · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 36 25
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
            linarith only [h]
          · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 37 19
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
            linarith only [h]
          · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 37 24
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
            linarith only [h]
          · have h := gapWindow_power hP h60060 hex cell2_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
              Certificates.NQ.den] at h ⊢
            linarith only [h]
          · have h := gapWindow_power hP h60060 hex cell2_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
              Certificates.NQ.den] at h ⊢
            linarith only [h]
          · have h := gapWindow_power hP h60060 hex cell2_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
              Certificates.NQ.den] at h ⊢
            linarith only [h]
          · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
            have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
            have h := gapGrowth_doubled hP h60060 hex cell2_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
              at h ⊢
            linarith only [h]
        · intro r hr hchoices
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have h := gapBin_translate hP hs.1 cell2_ok (i := 8) (by decide)
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum] at h ⊢
            linarith only [h]
          · have h := gapBin_translate hP hs.1 cell2_ok (i := 9) (by decide)
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum] at h ⊢
            linarith only [h]
          · have h := gapBin_translate hP hs.1 cell2_ok (i := 10) (by decide)
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum] at h ⊢
            linarith only [h]
          · have h := gapBin_translate hP hs.1 cell2_ok (i := 11) (by decide)
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum] at h ⊢
            linarith only [h]
          · have h := gapBin_le_site hP hs.1 cell2_ok 37
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
            linarith only [h]
          · have h := gapPrefix_lev hP h60060 cell2_ok hs 6
              (t := ⟨7531, 3521⟩) (nlo := ⟨35200, 1470⟩) (nhi := ⟨14080, 586⟩) (cap := ⟨4009, 28175⟩)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
              Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
            linarith only [h]
          · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
            have h := gapWindow_diverging hP cell2_ok hs.1 (by decide) hbranch
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
              at h ⊢
            linarith only [h]
          · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 31 30
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
            linarith only [h]
          · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 36 25
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
            linarith only [h]
          · have h := gapPair_doubled hP h60060 hex cell2_ok hs (p := 1) (by decide) 37 24
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
            linarith only [h]
          · have h := gapPrefix_lev hP h60060 cell2_ok hs 1
              (t := ⟨766, 586⟩) (nlo := ⟨35200, 1470⟩) (nhi := ⟨14080, 586⟩) (cap := ⟨179, 3521⟩)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
              Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
            linarith only [h]
          · have h := gapWindow_power hP h60060 hex cell2_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
              Certificates.NQ.den] at h ⊢
            linarith only [h]
          · have h := gapWindow_power hP h60060 hex cell2_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
              edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
              Certificates.NQ.den] at h ⊢
            linarith only [h]
          · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
            have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
            have h := gapGrowth_doubled hP h60060 hex cell2_ok hs (p := 1) (i := 12) (j := 11) (k := 3) (by decide) (by decide +kernel) hg
            rw [rowValue_eq_terms (L := cell2) (by decide +kernel)]
            norm_num [cell2, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
              at h ⊢
            linarith only [h]

private theorem gap_rows_3 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell3.lo : ℝ) ≤ a) (hhi : a ≤ (cell3.hi : ℝ)) : GapRowsHold cell3 tree3 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell3_ok hlo hhi
  simp only [GapRowsHold, tree3, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 12) (by decide)
      rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
      norm_num [cell3, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 25) (by decide)
      rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
      norm_num [cell3, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell3_ok hs 31 5
      rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
      norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
      norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell3_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11
      rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
      norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell3_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
      norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 11) (by decide)
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 18) (by decide)
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 19) (by decide)
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapBin_le_site hP hs.1 cell3_ok 37
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell3_ok hs 31 5
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 31 30
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 36 25
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 37 17
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell3_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 10
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell3_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell3_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 17
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
        have h := gapGrowth_doubled hP h60060 hex cell3_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg
        rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
        norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 5) (by decide)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 6) (by decide)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 7) (by decide)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 11) (by decide)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 12) (by decide)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell3_ok 37
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have h := gapWindow_diverging hP cell3_ok hs.1 (by decide) hbranch
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have h := gapPair_tripled hP hclass hex cell3_ok hs 31 5
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 37 19
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell3_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 10
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell3_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell3_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell3_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h := gapBin_translate hP hs.1 cell3_ok (i := 8) (by decide)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell3_ok (i := 9) (by decide)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell3_ok (i := 10) (by decide)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell3_ok (i := 11) (by decide)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell3_ok 37
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPrefix_lev hP h60060 cell3_ok hs 6
            (t := ⟨18719, 8825⟩) (nlo := ⟨70400, 2948⟩) (nhi := ⟨35200, 1470⟩) (cap := ⟨9893, 70607⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have h := gapPrefix_lev hP h60060 cell3_ok hs 7
            (t := ⟨3365, 1470⟩) (nlo := ⟨70400, 2948⟩) (nhi := ⟨35200, 1470⟩) (cap := ⟨39706969, 242926823⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have h := gapWindow_diverging hP cell3_ok hs.1 (by decide) hbranch
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell3_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPrefix_lev hP h60060 cell3_ok hs 1
            (t := ⟨1894, 1470⟩) (nlo := ⟨70400, 2948⟩) (nhi := ⟨35200, 1470⟩) (cap := ⟨289, 5883⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell3_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell3_ok hs (p := 1) (i := 12) (j := 11) (k := 3) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell3) (by decide +kernel)]
          norm_num [cell3, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]

private theorem gap_rows_4 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell4.lo : ℝ) ≤ a) (hhi : a ≤ (cell4.hi : ℝ)) : GapRowsHold cell4 tree4 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell4_ok hlo hhi
  simp only [GapRowsHold, tree4, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 12) (by decide)
      rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
      norm_num [cell4, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 25) (by decide)
      rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
      norm_num [cell4, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell4_ok hs 31 5
      rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
      norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell4_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
      norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell4_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11
      rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
      norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell4_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
      norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 12) (by decide)
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 17) (by decide)
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 18) (by decide)
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 19) (by decide)
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapBin_le_site hP hs.1 cell4_ok 37
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell4_ok hs 31 5
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell4_ok hs (p := 1) (by decide) 31 30
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell4_ok hs (p := 1) (by decide) 36 25
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell4_ok hs (p := 1) (by decide) 37 18
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell4_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell4_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 10
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell4_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell4_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 16
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
        have h := gapGrowth_doubled hP h60060 hex cell4_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := gapBin_le_site hP hs.1 cell4_ok 37
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPrefix_lev hP h60060 cell4_ok hs 6
          (t := ⟨12407, 5897⟩) (nlo := ⟨17600, 738⟩) (nhi := ⟨70400, 2948⟩) (cap := ⟨6509, 47183⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
          Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
        linarith only [h]
      · have h := gapPrefix_lev hP h60060 cell4_ok hs 7
          (t := ⟨6695, 2948⟩) (nlo := ⟨17600, 738⟩) (nhi := ⟨70400, 2948⟩) (cap := ⟨19543381, 122041415⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
          Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have h := gapWindow_diverging hP cell4_ok hs.1 (by decide) hbranch
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell4_ok hs (p := 1) (by decide) 31 30
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell4_ok hs (p := 1) (by decide) 36 25
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell4_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell4_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell4_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
        rw [rowValue_eq_terms (L := cell4) (by decide +kernel)]
        norm_num [cell4, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]

private theorem gap_rows_5 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell5.lo : ℝ) ≤ a) (hhi : a ≤ (cell5.hi : ℝ)) : GapRowsHold cell5 tree5 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell5_ok hlo hhi
  simp only [GapRowsHold, tree5, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell5_ok hs.1 (by decide) hbranch (i := 0) (by decide)
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell5_ok hs.1 (by decide) hbranch (i := 19) (by decide)
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapBin_le_site hP hs.1 cell5_ok 37
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell5_ok hs (p := 1) (by decide) 31 30
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell5_ok hs (p := 1) (by decide) 36 25
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell5_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell5_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 6
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell5_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell5_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := gapBin_le_site hP hs.1 cell5_ok 37
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPrefix_lev hP h60060 cell5_ok hs 6
        (t := ⟨9251, 4433⟩) (nlo := ⟨70400, 2962⟩) (nhi := ⟨17600, 738⟩) (cap := ⟨4817, 35471⟩)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
        Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
      linarith only [h]
    · have h := gapPrefix_lev hP h60060 cell5_ok hs 7
        (t := ⟨1665, 738⟩) (nlo := ⟨70400, 2962⟩) (nhi := ⟨17600, 738⟩) (cap := ⟨19231587, 122620791⟩)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
        Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
      have h := gapWindow_diverging hP cell5_ok hs.1 (by decide) hbranch
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
        at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell5_ok hs (p := 1) (by decide) 31 30
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell5_ok hs (p := 1) (by decide) 36 25
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell5_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell5_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell5_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell5) (by decide +kernel)]
      norm_num [cell5, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]

private theorem gap_rows_6 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell6.lo : ℝ) ≤ a) (hhi : a ≤ (cell6.hi : ℝ)) : GapRowsHold cell6 tree6 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell6_ok hlo hhi
  simp only [GapRowsHold, tree6, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 6) (by decide)
      rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
      norm_num [cell6, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 25) (by decide)
      rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
      norm_num [cell6, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell6_ok hs 31 5
      rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
      norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell6_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
      norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell6_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
      rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
      norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell6_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
      norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 6) (by decide)
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 13) (by decide)
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 17) (by decide)
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 18) (by decide)
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 19) (by decide)
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapBin_translate hP hs.1 cell6_ok (i := 20) (by decide)
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum] at h ⊢
        linarith only [h]
      · have h := gapBin_le_site hP hs.1 cell6_ok 37
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell6_ok hs 31 5
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell6_ok hs (p := 1) (by decide) 31 30
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell6_ok hs (p := 1) (by decide) 36 25
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell6_ok hs (p := 1) (by decide) 37 16
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell6_ok hs (p := 1) (by decide) 37 20
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell6_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell6_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 10
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell6_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell6_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
        have h := gapGrowth_doubled hP h60060 hex cell6_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := gapBin_le_site hP hs.1 cell6_ok 37
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPrefix_lev hP h60060 cell6_ok hs 6
          (t := ⟨36787, 17777⟩) (nlo := ⟨640, 26⟩) (nhi := ⟨70400, 2962⟩) (cap := ⟨19009, 142223⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
          Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
        linarith only [h]
      · have h := gapPrefix_lev hP h60060 cell6_ok hs 7
          (t := ⟨6625, 2962⟩) (nlo := ⟨640, 26⟩) (nhi := ⟨70400, 2962⟩) (cap := ⟨1831, 11851⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
          Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have h := gapWindow_diverging hP cell6_ok hs.1 (by decide) hbranch
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell6_ok hs (p := 1) (by decide) 31 30
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell6_ok hs (p := 1) (by decide) 36 25
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell6_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell6_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell6_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
        rw [rowValue_eq_terms (L := cell6) (by decide +kernel)]
        norm_num [cell6, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]

private theorem gap_rows_7 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell7.lo : ℝ) ≤ a) (hhi : a ≤ (cell7.hi : ℝ)) : GapRowsHold cell7 tree7 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell7_ok hlo hhi
  simp only [GapRowsHold, tree7, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 0) (by decide)
      rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
      norm_num [cell7, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 19) (by decide)
      rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
      norm_num [cell7, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapBin_le_site hP hs.1 cell7_ok 37
      rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
      norm_num [cell7, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 31 30
      rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
      norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 36 25
      rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
      norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
      norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 6
      rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
      norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
      rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
      norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
      norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 6) (by decide)
        rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
        norm_num [cell7, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 25) (by decide)
        rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
        norm_num [cell7, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell7_ok hs 31 5
        rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
        norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
        norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
        rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
        norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
        rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
        norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 0) (by decide)
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 1) (by decide)
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 6) (by decide)
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell7_ok (i := 14) (by decide)
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell7_ok (i := 20) (by decide)
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell7_ok 37
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_tripled hP hclass hex cell7_ok hs 31 5
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 37 19
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell7_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell7_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h := gapPrefix_lev hP h60060 cell7_ok hs 0
            (t := ⟨625, 593⟩) (nlo := ⟨70400, 2976⟩) (nhi := ⟨640, 26⟩) (cap := ⟨19, 620⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell7_ok (i := 14) (by decide)
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell7_ok (i := 20) (by decide)
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell7_ok 37
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPrefix_lev hP h60060 cell7_ok hs 7
            (t := ⟨659, 296⟩) (nlo := ⟨70400, 2976⟩) (nhi := ⟨640, 26⟩) (cap := ⟨181, 1187⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell7_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell7_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell7_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 4) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell7_ok hs (p := 1) (i := 6) (j := 18) (k := 4) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell7) (by decide +kernel)]
          norm_num [cell7, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]

private theorem gap_rows_8 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell8.lo : ℝ) ≤ a) (hhi : a ≤ (cell8.hi : ℝ)) : GapRowsHold cell8 tree8 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell8_ok hlo hhi
  simp only [GapRowsHold, tree8, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 0) (by decide)
      rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
      norm_num [cell8, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 19) (by decide)
      rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
      norm_num [cell8, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapBin_le_site hP hs.1 cell8_ok 37
      rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
      norm_num [cell8, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 31 30
      rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
      norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 36 25
      rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
      norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
      norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 6
      rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
      norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
      rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
      norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
      norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 18) (by decide)
        rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
        norm_num [cell8, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 25) (by decide)
        rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
        norm_num [cell8, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell8_ok hs 31 5
        rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
        norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
        norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11
        rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
        norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 17
        rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
        norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 0) (by decide)
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 1) (by decide)
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 6) (by decide)
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell8_ok (i := 14) (by decide)
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell8_ok (i := 20) (by decide)
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell8_ok 37
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_tripled hP hclass hex cell8_ok hs 31 5
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 37 19
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell8_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell8_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h := gapPrefix_lev hP h60060 cell8_ok hs 0
            (t := ⟨291239, 278717⟩) (nlo := ⟨100000, 4232⟩) (nhi := ⟨100000, 4222⟩) (cap := ⟨2871, 97128⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell8_ok (i := 14) (by decide)
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell8_ok (i := 20) (by decide)
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell8_ok 37
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPrefix_lev hP h60060 cell8_ok hs 7
            (t := ⟨102735, 46452⟩) (nlo := ⟨100000, 4232⟩) (nhi := ⟨100000, 4222⟩) (cap := ⟨28141, 185811⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell8_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell8_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell8_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 4) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell8_ok hs (p := 1) (i := 6) (j := 18) (k := 4) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell8) (by decide +kernel)]
          norm_num [cell8, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]

private theorem gap_rows_9 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell9.lo : ℝ) ≤ a) (hhi : a ≤ (cell9.hi : ℝ)) : GapRowsHold cell9 tree9 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell9_ok hlo hhi
  simp only [GapRowsHold, tree9, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 0) (by decide)
      rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
      norm_num [cell9, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 25) (by decide)
      rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
      norm_num [cell9, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell9_ok hs 31 6
      rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
      norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
      norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
      rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
      norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
      norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 0) (by decide)
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 12) (by decide)
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 13) (by decide)
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 19) (by decide)
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapBin_le_site hP hs.1 cell9_ok 37
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell9_ok hs 31 6
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 31 30
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 36 25
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 37 19
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
        have h := gapGrowth_doubled hP h60060 hex cell9_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg
        rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
        norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 0) (by decide)
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 1) (by decide)
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 6) (by decide)
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell9_ok (i := 14) (by decide)
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell9_ok (i := 20) (by decide)
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell9_ok 37
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 2) (h := 8) (by decide) (by decide) (by decide) 13
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapPair_tripled hP hclass hex cell9_ok hs 31 5
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 37 19
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell9_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell9_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h := gapPrefix_lev hP h60060 cell9_ok hs 0
            (t := ⟨95723, 93125⟩) (nlo := ⟨50000, 2118⟩) (nhi := ⟨100000, 4232⟩) (cap := ⟨2641, 97358⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell9_ok (i := 14) (by decide)
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell9_ok (i := 20) (by decide)
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell9_ok 37
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPrefix_lev hP h60060 cell9_ok hs 7
            (t := ⟨102185, 46562⟩) (nlo := ⟨50000, 2118⟩) (nhi := ⟨100000, 4232⟩) (cap := ⟨27811, 186251⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell9_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell9_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell9_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 4) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell9_ok hs (p := 1) (i := 6) (j := 18) (k := 4) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell9) (by decide +kernel)]
          norm_num [cell9, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]

private theorem gap_rows_10 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell10.lo : ℝ) ≤ a) (hhi : a ≤ (cell10.hi : ℝ)) : GapRowsHold cell10 tree10 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell10_ok hlo hhi
  simp only [GapRowsHold, tree10, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell10_ok hs.1 (by decide) hbranch (i := 0) (by decide)
      rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
      norm_num [cell10, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell10_ok hs.1 (by decide) hbranch (i := 25) (by decide)
      rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
      norm_num [cell10, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_tripled hP hclass hex cell10_ok hs 31 6
      rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
      norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell10_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
      norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell10_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
      rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
      norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell10_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
      norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell10_ok hs.1 (by decide) hbranch (i := 0) (by decide)
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell10_ok hs.1 (by decide) hbranch (i := 1) (by decide)
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell10_ok hs.1 (by decide) hbranch (i := 6) (by decide)
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapBin_le_site hP hs.1 cell10_ok 37
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell10_ok hs (p := 2) (h := 8) (by decide) (by decide) (by decide) 13
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell10_ok hs 19 18
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell10_ok hs 31 6
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell10_ok hs (p := 1) (by decide) 31 30
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell10_ok hs (p := 1) (by decide) 36 25
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell10_ok hs (p := 1) (by decide) 37 19
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell10_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell10_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
        have h := gapGrowth_doubled hP h60060 hex cell10_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := gapBin_le_site hP hs.1 cell10_ok 0
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapBin_le_site hP hs.1 cell10_ok 37
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPrefix_lev hP h60060 cell10_ok hs 7
          (t := ⟨50955, 23308⟩) (nlo := ⟨100000, 4242⟩) (nhi := ⟨50000, 2118⟩) (cap := ⟨13823, 93235⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
          Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell10_ok hs 19 18
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell10_ok hs (p := 1) (by decide) 31 30
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell10_ok hs (p := 1) (by decide) 36 25
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell10_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell10_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell10_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell10_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 4) hbranch (by decide) (by decide)
        have h := gapGrowth_doubled hP h60060 hex cell10_ok hs (p := 1) (i := 6) (j := 19) (k := 4) (by decide) (by decide +kernel) hg
        rw [rowValue_eq_terms (L := cell10) (by decide +kernel)]
        norm_num [cell10, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
          at h ⊢
        linarith only [h]

private theorem gap_rows_11 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell11.lo : ℝ) ≤ a) (hhi : a ≤ (cell11.hi : ℝ)) : GapRowsHold cell11 tree11 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell11_ok hlo hhi
  simp only [GapRowsHold, tree11, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 0) (by decide)
      rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
      norm_num [cell11, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      have h := gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 19) (by decide)
      rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
      norm_num [cell11, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
        max_def] at h ⊢
      linarith only [h]
    · have h := gapBin_le_site hP hs.1 cell11_ok 37
      rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
      norm_num [cell11, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 31 30
      rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
      norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 36 25
      rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
      norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 37 24
      rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
      norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 6
      rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
      norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
      rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
      norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
    · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
      rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
      norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
        edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
        Certificates.NQ.den] at h ⊢
      linarith only [h]
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 0) (by decide)
        rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
        norm_num [cell11, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        have h := gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 25) (by decide)
        rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
        norm_num [cell11, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
          max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_tripled hP hclass hex cell11_ok hs 31 6
        rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
        norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 37 24
        rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
        norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
        rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
        norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
      · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
        rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
        norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
          edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
          Certificates.NQ.den] at h ⊢
        linarith only [h]
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 0) (by decide)
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 1) (by decide)
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          have h := gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 6) (by decide)
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
            max_def] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell11_ok (i := 14) (by decide)
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell11_ok (i := 20) (by decide)
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell11_ok 37
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 2) (h := 8) (by decide) (by decide) (by decide) 13
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapPair_tripled hP hclass hex cell11_ok hs 31 6
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 37 19
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell11_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell11_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have h := gapBin_le_site hP hs.1 cell11_ok 0
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell11_ok (i := 14) (by decide)
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_translate hP hs.1 cell11_ok (i := 20) (by decide)
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum] at h ⊢
          linarith only [h]
        · have h := gapBin_le_site hP hs.1 cell11_ok 37
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPrefix_lev hP h60060 cell11_ok hs 7
            (t := ⟨101635, 46672⟩) (nlo := ⟨100000, 4252⟩) (nhi := ⟨100000, 4242⟩) (cap := ⟨27481, 186691⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
            Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 31 30
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 36 25
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapPair_doubled hP h60060 hex cell11_ok hs (p := 1) (by decide) 37 24
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have h := gapWindow_power hP h60060 hex cell11_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
            edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
            Certificates.NQ.den] at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell11_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 4) hbranch (by decide) (by decide)
          have h := gapGrowth_doubled hP h60060 hex cell11_ok hs (p := 1) (i := 6) (j := 19) (k := 4) (by decide) (by decide +kernel) hg
          rw [rowValue_eq_terms (L := cell11) (by decide +kernel)]
          norm_num [cell11, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
            at h ⊢
          linarith only [h]

private theorem gap_rows_12 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell12.lo : ℝ) ≤ a) (hhi : a ≤ (cell12.hi : ℝ)) : GapRowsHold cell12 tree12 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell12_ok hlo hhi
  simp only [GapRowsHold, tree12, Tree.rowsHold]
  intro r hr hchoices
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := gapBin_le_site hP hs.1 cell12_ok 36
    rw [rowValue_eq_terms (L := cell12) (by decide +kernel)]
    norm_num [cell12, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPrefix_lev hP h60060 cell12_ok hs 6
      (t := ⟨101085, 46782⟩) (nlo := ⟨100000, 4262⟩) (nhi := ⟨100000, 4252⟩) (cap := ⟨27151, 187131⟩)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [rowValue_eq_terms (L := cell12) (by decide +kernel)]
    norm_num [cell12, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
      Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
    linarith only [h]
  · have h := gapPair_tripled hP hclass hex cell12_ok hs 18 17
    rw [rowValue_eq_terms (L := cell12) (by decide +kernel)]
    norm_num [cell12, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_tripled hP hclass hex cell12_ok hs 24 11
    rw [rowValue_eq_terms (L := cell12) (by decide +kernel)]
    norm_num [cell12, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_tripled hP hclass hex cell12_ok hs 30 5
    rw [rowValue_eq_terms (L := cell12) (by decide +kernel)]
    norm_num [cell12, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell12_ok hs (p := 1) (by decide) 30 29
    rw [rowValue_eq_terms (L := cell12) (by decide +kernel)]
    norm_num [cell12, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell12_ok hs (p := 1) (by decide) 35 24
    rw [rowValue_eq_terms (L := cell12) (by decide +kernel)]
    norm_num [cell12, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell12_ok hs (p := 1) (by decide) 36 18
    rw [rowValue_eq_terms (L := cell12) (by decide +kernel)]
    norm_num [cell12, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell12_ok hs (p := 1) (by decide) 36 23
    rw [rowValue_eq_terms (L := cell12) (by decide +kernel)]
    norm_num [cell12, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapWindow_power hP h60060 hex cell12_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 12
    rw [rowValue_eq_terms (L := cell12) (by decide +kernel)]
    norm_num [cell12, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
      Certificates.NQ.den] at h ⊢
    linarith only [h]

private theorem gap_rows_13 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell13.lo : ℝ) ≤ a) (hhi : a ≤ (cell13.hi : ℝ)) : GapRowsHold cell13 tree13 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell13_ok hlo hhi
  simp only [GapRowsHold, tree13, Tree.rowsHold]
  intro r hr hchoices
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := gapBin_le_site hP hs.1 cell13_ok 36
    rw [rowValue_eq_terms (L := cell13) (by decide +kernel)]
    norm_num [cell13, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPrefix_lev hP h60060 cell13_ok hs 6
      (t := ⟨100535, 46892⟩) (nlo := ⟨100000, 4272⟩) (nhi := ⟨100000, 4262⟩) (cap := ⟨26821, 187571⟩)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [rowValue_eq_terms (L := cell13) (by decide +kernel)]
    norm_num [cell13, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
      Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
    linarith only [h]
  · have h := gapPair_tripled hP hclass hex cell13_ok hs 18 17
    rw [rowValue_eq_terms (L := cell13) (by decide +kernel)]
    norm_num [cell13, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_tripled hP hclass hex cell13_ok hs 24 11
    rw [rowValue_eq_terms (L := cell13) (by decide +kernel)]
    norm_num [cell13, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_tripled hP hclass hex cell13_ok hs 30 5
    rw [rowValue_eq_terms (L := cell13) (by decide +kernel)]
    norm_num [cell13, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell13_ok hs (p := 1) (by decide) 30 29
    rw [rowValue_eq_terms (L := cell13) (by decide +kernel)]
    norm_num [cell13, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell13_ok hs (p := 1) (by decide) 35 24
    rw [rowValue_eq_terms (L := cell13) (by decide +kernel)]
    norm_num [cell13, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell13_ok hs (p := 1) (by decide) 36 18
    rw [rowValue_eq_terms (L := cell13) (by decide +kernel)]
    norm_num [cell13, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell13_ok hs (p := 1) (by decide) 36 23
    rw [rowValue_eq_terms (L := cell13) (by decide +kernel)]
    norm_num [cell13, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapWindow_power hP h60060 hex cell13_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 12
    rw [rowValue_eq_terms (L := cell13) (by decide +kernel)]
    norm_num [cell13, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
      Certificates.NQ.den] at h ⊢
    linarith only [h]

private theorem gap_rows_14 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (hex : 3 / 55 < P (67 / 220))
    (hlo : (cell14.lo : ℝ) ≤ a) (hhi : a ≤ (cell14.hi : ℝ)) : GapRowsHold cell14 tree14 P a := by
  have h60060 := hclass.mono fun _ h => h.1
  have hs := gapScale_of_cell cell14_ok hlo hhi
  simp only [GapRowsHold, tree14, Tree.rowsHold]
  intro r hr hchoices
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := gapBin_le_site hP hs.1 cell14_ok 36
    rw [rowValue_eq_terms (L := cell14) (by decide +kernel)]
    norm_num [cell14, List.map, List.sum, siteCap, edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPrefix_lev hP h60060 cell14_ok hs 6
      (t := ⟨99985, 47002⟩) (nlo := ⟨100000, 4282⟩) (nhi := ⟨100000, 4272⟩) (cap := ⟨26491, 188011⟩)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [rowValue_eq_terms (L := cell14) (by decide +kernel)]
    norm_num [cell14, List.map, List.sum, gapSpan, Certificates.NQ.val, Certificates.NQ.den,
      Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] at h ⊢
    linarith only [h]
  · have h := gapPair_tripled hP hclass hex cell14_ok hs 18 17
    rw [rowValue_eq_terms (L := cell14) (by decide +kernel)]
    norm_num [cell14, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_tripled hP hclass hex cell14_ok hs 24 11
    rw [rowValue_eq_terms (L := cell14) (by decide +kernel)]
    norm_num [cell14, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_tripled hP hclass hex cell14_ok hs 30 5
    rw [rowValue_eq_terms (L := cell14) (by decide +kernel)]
    norm_num [cell14, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell14_ok hs (p := 1) (by decide) 30 29
    rw [rowValue_eq_terms (L := cell14) (by decide +kernel)]
    norm_num [cell14, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell14_ok hs (p := 1) (by decide) 35 24
    rw [rowValue_eq_terms (L := cell14) (by decide +kernel)]
    norm_num [cell14, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell14_ok hs (p := 1) (by decide) 36 18
    rw [rowValue_eq_terms (L := cell14) (by decide +kernel)]
    norm_num [cell14, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapPair_doubled hP h60060 hex cell14_ok hs (p := 1) (by decide) 36 23
    rw [rowValue_eq_terms (L := cell14) (by decide +kernel)]
    norm_num [cell14, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def] at h ⊢
    linarith only [h]
  · have h := gapWindow_power hP h60060 hex cell14_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 12
    rw [rowValue_eq_terms (L := cell14) (by decide +kernel)]
    norm_num [cell14, List.map, List.sum, gapWindow, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
      edge, nlo, Certificates.Row3Lower.cut, max_def, Certificates.Row3Caps.beta, Certificates.NQ.val,
      Certificates.NQ.den] at h ⊢
    linarith only [h]

/-- The checked cells fill the scale gap between the two middle meshes. -/
theorem gap_mesh :
    ScaledPrefixBound 60060 (67 / 220) (3 / 55) (2921 / 70400) (4283 / 100000) := by
  have h := scaledPrefixBound_of_gap_cells records records_ok records_chain (by
    intro U S P a L T hmem hP hS hex hlo hhi
    simp only [records, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact gap_rows_0 hP hS hex hlo hhi
    · exact gap_rows_1 hP hS hex hlo hhi
    · exact gap_rows_2 hP hS hex hlo hhi
    · exact gap_rows_3 hP hS hex hlo hhi
    · exact gap_rows_4 hP hS hex hlo hhi
    · exact gap_rows_5 hP hS hex hlo hhi
    · exact gap_rows_6 hP hS hex hlo hhi
    · exact gap_rows_7 hP hS hex hlo hhi
    · exact gap_rows_8 hP hS hex hlo hhi
    · exact gap_rows_9 hP hS hex hlo hhi
    · exact gap_rows_10 hP hS hex hlo hhi
    · exact gap_rows_11 hP hS hex hlo hhi
    · exact gap_rows_12 hP hS hex hlo hhi
    · exact gap_rows_13 hP hS hex hlo hhi
    · exact gap_rows_14 hP hS hex hlo hhi)
  norm_num at h
  exact h

end Erdos361.Row3
