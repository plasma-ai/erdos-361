module

public import Erdos361.Exact.TenSideMidMeshRows
public import Erdos361.Certificates.Row3Gap.Data
import Erdos361.UpperBound.Rows.Row3.PurePower
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical witnesses for the order-ten switch, cells 5 to 9 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal.TenMesh

open Row3 Shared
open Certificates.Row3Gap

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

-- Each selected row is a physical window estimate in units of the least period.
local macro "check_mesh_row " L:ident h:term : tactic => `(tactic| (
  have bound := $h
  rw [rowValue_eq_terms (L := $L) (by decide +kernel)]
  norm_num [cell5, cell6, cell7, cell8, cell9,
    List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
    gapWindow, gapSpan, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    Certificates.Row3Caps.beta, Certificates.NQ.val, Certificates.NQ.den, max_def] at bound ⊢
  linarith only [bound]))

set_option maxHeartbeats 8000000 in
theorem gap_rows_5 (D : Caps U S P a)
    (hlo : (cell5.lo : ℝ) ≤ a) (hhi : a ≤ (cell5.hi : ℝ)) : GapRowsHold cell5 tree5 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell5_ok hlo hhi
  simp only [GapRowsHold, tree5, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell5 (gapBin_fixed hP cell5_ok hs.1 (by decide) hbranch (i := 0) (by decide))
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell5 (gapBin_fixed hP cell5_ok hs.1 (by decide) hbranch (i := 19) (by decide))
    · check_mesh_row cell5 (gapBin_le_site hP hs.1 cell5_ok 37)
    · check_mesh_row cell5 (gapPair_doubled_eq D cell5_ok hs (p := 1) (by decide) 31 30)
    · check_mesh_row cell5 (gapPair_doubled_eq D cell5_ok hs (p := 1) (by decide) 36 25)
    · check_mesh_row cell5 (gapPair_doubled_eq D cell5_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell5 (gapWindow_power_eq D cell5_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 6)
    · check_mesh_row cell5 (gapWindow_power_eq D cell5_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
    · check_mesh_row cell5 (gapWindow_power_eq D cell5_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · check_mesh_row cell5 (gapBin_le_site hP hs.1 cell5_ok 37)
    · check_mesh_row cell5 (gapPrefix_lev hP h60060 cell5_ok hs 6
        (t := ⟨9251, 4433⟩) (nlo := ⟨70400, 2962⟩) (nhi := ⟨17600, 738⟩) (cap := ⟨4817, 35471⟩)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · check_mesh_row cell5 (gapPrefix_lev hP h60060 cell5_ok hs 7
        (t := ⟨1665, 738⟩) (nlo := ⟨70400, 2962⟩) (nhi := ⟨17600, 738⟩) (cap := ⟨19231587, 122620791⟩)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
      check_mesh_row cell5 (gapWindow_diverging hP cell5_ok hs.1 (by decide) hbranch)
    · check_mesh_row cell5 (gapPair_doubled_eq D cell5_ok hs (p := 1) (by decide) 31 30)
    · check_mesh_row cell5 (gapPair_doubled_eq D cell5_ok hs (p := 1) (by decide) 36 25)
    · check_mesh_row cell5 (gapPair_doubled_eq D cell5_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell5 (gapWindow_power_eq D cell5_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
    · check_mesh_row cell5 (gapWindow_power_eq D cell5_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)

set_option maxHeartbeats 8000000 in
theorem gap_rows_6 (D : Caps U S P a)
    (hlo : (cell6.lo : ℝ) ≤ a) (hhi : a ≤ (cell6.hi : ℝ)) : GapRowsHold cell6 tree6 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell6_ok hlo hhi
  simp only [GapRowsHold, tree6, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell6 (gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 6) (by decide))
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell6 (gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 25) (by decide))
    · check_mesh_row cell6 (gapPair_tripled_eq D cell6_ok hs 31 5)
    · check_mesh_row cell6 (gapPair_doubled_eq D cell6_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell6 (gapWindow_power_eq D cell6_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
    · check_mesh_row cell6 (gapWindow_power_eq D cell6_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell6 (gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 6) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell6 (gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 13) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell6 (gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 17) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell6 (gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 18) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell6 (gapBin_fixed hP cell6_ok hs.1 (by decide) hbranch (i := 19) (by decide))
      · check_mesh_row cell6 (gapBin_translate hP hs.1 cell6_ok (i := 20) (by decide))
      · check_mesh_row cell6 (gapBin_le_site hP hs.1 cell6_ok 37)
      · check_mesh_row cell6 (gapPair_tripled_eq D cell6_ok hs 31 5)
      · check_mesh_row cell6 (gapPair_doubled_eq D cell6_ok hs (p := 1) (by decide) 31 30)
      · check_mesh_row cell6 (gapPair_doubled_eq D cell6_ok hs (p := 1) (by decide) 36 25)
      · check_mesh_row cell6 (gapPair_doubled_eq D cell6_ok hs (p := 1) (by decide) 37 16)
      · check_mesh_row cell6 (gapPair_doubled_eq D cell6_ok hs (p := 1) (by decide) 37 20)
      · check_mesh_row cell6 (gapPair_doubled_eq D cell6_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell6 (gapWindow_power_eq D cell6_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 10)
      · check_mesh_row cell6 (gapWindow_power_eq D cell6_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
      · check_mesh_row cell6 (gapWindow_power_eq D cell6_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
        check_mesh_row cell6 (gapGrowth_doubled_eq D cell6_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg)
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · check_mesh_row cell6 (gapBin_le_site hP hs.1 cell6_ok 37)
      · check_mesh_row cell6 (gapPrefix_lev hP h60060 cell6_ok hs 6
          (t := ⟨36787, 17777⟩) (nlo := ⟨640, 26⟩) (nhi := ⟨70400, 2962⟩) (cap := ⟨19009, 142223⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      · check_mesh_row cell6 (gapPrefix_lev hP h60060 cell6_ok hs 7
          (t := ⟨6625, 2962⟩) (nlo := ⟨640, 26⟩) (nhi := ⟨70400, 2962⟩) (cap := ⟨1831, 11851⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
        check_mesh_row cell6 (gapWindow_diverging hP cell6_ok hs.1 (by decide) hbranch)
      · check_mesh_row cell6 (gapPair_doubled_eq D cell6_ok hs (p := 1) (by decide) 31 30)
      · check_mesh_row cell6 (gapPair_doubled_eq D cell6_ok hs (p := 1) (by decide) 36 25)
      · check_mesh_row cell6 (gapPair_doubled_eq D cell6_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell6 (gapWindow_power_eq D cell6_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
      · check_mesh_row cell6 (gapWindow_power_eq D cell6_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)

set_option maxHeartbeats 8000000 in
theorem gap_rows_7 (D : Caps U S P a)
    (hlo : (cell7.lo : ℝ) ≤ a) (hhi : a ≤ (cell7.hi : ℝ)) : GapRowsHold cell7 tree7 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell7_ok hlo hhi
  simp only [GapRowsHold, tree7, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell7 (gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 0) (by decide))
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell7 (gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 19) (by decide))
    · check_mesh_row cell7 (gapBin_le_site hP hs.1 cell7_ok 37)
    · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 31 30)
    · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 36 25)
    · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 6)
    · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
    · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell7 (gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 6) (by decide))
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell7 (gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 25) (by decide))
      · check_mesh_row cell7 (gapPair_tripled_eq D cell7_ok hs 31 5)
      · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
      · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell7 (gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 0) (by decide))
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell7 (gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 1) (by decide))
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell7 (gapBin_fixed hP cell7_ok hs.1 (by decide) hbranch (i := 6) (by decide))
        · check_mesh_row cell7 (gapBin_translate hP hs.1 cell7_ok (i := 14) (by decide))
        · check_mesh_row cell7 (gapBin_translate hP hs.1 cell7_ok (i := 20) (by decide))
        · check_mesh_row cell7 (gapBin_le_site hP hs.1 cell7_ok 37)
        · check_mesh_row cell7 (gapPair_tripled_eq D cell7_ok hs 31 5)
        · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 37 19)
        · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7)
        · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
        · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13)
        · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell7 (gapGrowth_doubled_eq D cell7_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg)
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell7 (gapGrowth_doubled_eq D cell7_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg)
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · check_mesh_row cell7 (gapPrefix_lev hP h60060 cell7_ok hs 0
            (t := ⟨625, 593⟩) (nlo := ⟨70400, 2976⟩) (nhi := ⟨640, 26⟩) (cap := ⟨19, 620⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · check_mesh_row cell7 (gapBin_translate hP hs.1 cell7_ok (i := 14) (by decide))
        · check_mesh_row cell7 (gapBin_translate hP hs.1 cell7_ok (i := 20) (by decide))
        · check_mesh_row cell7 (gapBin_le_site hP hs.1 cell7_ok 37)
        · check_mesh_row cell7 (gapPrefix_lev hP h60060 cell7_ok hs 7
            (t := ⟨659, 296⟩) (nlo := ⟨70400, 2976⟩) (nhi := ⟨640, 26⟩) (cap := ⟨181, 1187⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell7 (gapPair_doubled_eq D cell7_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
        · check_mesh_row cell7 (gapWindow_power_eq D cell7_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell7 (gapGrowth_doubled_eq D cell7_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg)
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 4) hbranch (by decide) (by decide)
          check_mesh_row cell7 (gapGrowth_doubled_eq D cell7_ok hs (p := 1) (i := 6) (j := 18) (k := 4) (by decide) (by decide +kernel) hg)

set_option maxHeartbeats 8000000 in
theorem gap_rows_8 (D : Caps U S P a)
    (hlo : (cell8.lo : ℝ) ≤ a) (hhi : a ≤ (cell8.hi : ℝ)) : GapRowsHold cell8 tree8 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell8_ok hlo hhi
  simp only [GapRowsHold, tree8, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell8 (gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 0) (by decide))
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell8 (gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 19) (by decide))
    · check_mesh_row cell8 (gapBin_le_site hP hs.1 cell8_ok 37)
    · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 31 30)
    · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 36 25)
    · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 6)
    · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
    · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell8 (gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 18) (by decide))
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell8 (gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 25) (by decide))
      · check_mesh_row cell8 (gapPair_tripled_eq D cell8_ok hs 31 5)
      · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11)
      · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 17)
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell8 (gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 0) (by decide))
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell8 (gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 1) (by decide))
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell8 (gapBin_fixed hP cell8_ok hs.1 (by decide) hbranch (i := 6) (by decide))
        · check_mesh_row cell8 (gapBin_translate hP hs.1 cell8_ok (i := 14) (by decide))
        · check_mesh_row cell8 (gapBin_translate hP hs.1 cell8_ok (i := 20) (by decide))
        · check_mesh_row cell8 (gapBin_le_site hP hs.1 cell8_ok 37)
        · check_mesh_row cell8 (gapPair_tripled_eq D cell8_ok hs 31 5)
        · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 37 19)
        · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7)
        · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
        · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13)
        · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell8 (gapGrowth_doubled_eq D cell8_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg)
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell8 (gapGrowth_doubled_eq D cell8_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg)
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · check_mesh_row cell8 (gapPrefix_lev hP h60060 cell8_ok hs 0
            (t := ⟨291239, 278717⟩) (nlo := ⟨100000, 4232⟩) (nhi := ⟨100000, 4222⟩) (cap := ⟨2871, 97128⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · check_mesh_row cell8 (gapBin_translate hP hs.1 cell8_ok (i := 14) (by decide))
        · check_mesh_row cell8 (gapBin_translate hP hs.1 cell8_ok (i := 20) (by decide))
        · check_mesh_row cell8 (gapBin_le_site hP hs.1 cell8_ok 37)
        · check_mesh_row cell8 (gapPrefix_lev hP h60060 cell8_ok hs 7
            (t := ⟨102735, 46452⟩) (nlo := ⟨100000, 4232⟩) (nhi := ⟨100000, 4222⟩) (cap := ⟨28141, 185811⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell8 (gapPair_doubled_eq D cell8_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
        · check_mesh_row cell8 (gapWindow_power_eq D cell8_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell8 (gapGrowth_doubled_eq D cell8_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg)
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 4) hbranch (by decide) (by decide)
          check_mesh_row cell8 (gapGrowth_doubled_eq D cell8_ok hs (p := 1) (i := 6) (j := 18) (k := 4) (by decide) (by decide +kernel) hg)

set_option maxHeartbeats 8000000 in
theorem gap_rows_9 (D : Caps U S P a)
    (hlo : (cell9.lo : ℝ) ≤ a) (hhi : a ≤ (cell9.hi : ℝ)) : GapRowsHold cell9 tree9 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell9_ok hlo hhi
  simp only [GapRowsHold, tree9, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell9 (gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 0) (by decide))
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell9 (gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 25) (by decide))
    · check_mesh_row cell9 (gapPair_tripled_eq D cell9_ok hs 31 6)
    · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
    · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell9 (gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 0) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell9 (gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 12) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell9 (gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 13) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell9 (gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 19) (by decide))
      · check_mesh_row cell9 (gapBin_le_site hP hs.1 cell9_ok 37)
      · check_mesh_row cell9 (gapPair_tripled_eq D cell9_ok hs 31 6)
      · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 31 30)
      · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 36 25)
      · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 37 19)
      · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11)
      · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
      · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
        check_mesh_row cell9 (gapGrowth_doubled_eq D cell9_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg)
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell9 (gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 0) (by decide))
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell9 (gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 1) (by decide))
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell9 (gapBin_fixed hP cell9_ok hs.1 (by decide) hbranch (i := 6) (by decide))
        · check_mesh_row cell9 (gapBin_translate hP hs.1 cell9_ok (i := 14) (by decide))
        · check_mesh_row cell9 (gapBin_translate hP hs.1 cell9_ok (i := 20) (by decide))
        · check_mesh_row cell9 (gapBin_le_site hP hs.1 cell9_ok 37)
        · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 2) (h := 8) (by decide) (by decide) (by decide) 13)
        · check_mesh_row cell9 (gapPair_tripled_eq D cell9_ok hs 31 5)
        · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 37 19)
        · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7)
        · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
        · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell9 (gapGrowth_doubled_eq D cell9_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg)
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell9 (gapGrowth_doubled_eq D cell9_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg)
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · check_mesh_row cell9 (gapPrefix_lev hP h60060 cell9_ok hs 0
            (t := ⟨95723, 93125⟩) (nlo := ⟨50000, 2118⟩) (nhi := ⟨100000, 4232⟩) (cap := ⟨2641, 97358⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · check_mesh_row cell9 (gapBin_translate hP hs.1 cell9_ok (i := 14) (by decide))
        · check_mesh_row cell9 (gapBin_translate hP hs.1 cell9_ok (i := 20) (by decide))
        · check_mesh_row cell9 (gapBin_le_site hP hs.1 cell9_ok 37)
        · check_mesh_row cell9 (gapPrefix_lev hP h60060 cell9_ok hs 7
            (t := ⟨102185, 46562⟩) (nlo := ⟨50000, 2118⟩) (nhi := ⟨100000, 4232⟩) (cap := ⟨27811, 186251⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell9 (gapPair_doubled_eq D cell9_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
        · check_mesh_row cell9 (gapWindow_power_eq D cell9_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell9 (gapGrowth_doubled_eq D cell9_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg)
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 4) hbranch (by decide) (by decide)
          check_mesh_row cell9 (gapGrowth_doubled_eq D cell9_ok hs (p := 1) (i := 6) (j := 18) (k := 4) (by decide) (by decide +kernel) hg)

end Erdos361.Reciprocal.TenMesh
