module

public import Erdos361.Exact.TenSideMidMeshRows
public import Erdos361.Certificates.Row3Gap.Data
import Erdos361.UpperBound.Rows.Row3.PurePower
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical witnesses for the order-ten switch, cells 0 to 4 -/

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
  norm_num [cell0, cell1, cell2, cell3, cell4,
    List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
    gapWindow, gapSpan, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    Certificates.Row3Caps.beta, Certificates.NQ.val, Certificates.NQ.den, max_def] at bound ⊢
  linarith only [bound]))

set_option maxHeartbeats 8000000 in
theorem gap_rows_0 (D : Caps U S P a)
    (hlo : (cell0.lo : ℝ) ≤ a) (hhi : a ≤ (cell0.hi : ℝ)) : GapRowsHold cell0 tree0 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell0_ok hlo hhi
  simp only [GapRowsHold, tree0, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨20, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell0 (gapBin_fixed hP cell0_ok hs.1 (by decide) hbranch (i := 0) (by decide))
    · have hbranch := hchoices ((⟨20, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell0 (gapBin_fixed hP cell0_ok hs.1 (by decide) hbranch (i := 19) (by decide))
    · have hbranch := hchoices ((⟨20, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell0 (gapBin_fixed hP cell0_ok hs.1 (by decide) hbranch (i := 20) (by decide))
    · check_mesh_row cell0 (gapPair_tripled_eq D cell0_ok hs 26 12)
    · check_mesh_row cell0 (gapPair_tripled_eq D cell0_ok hs 32 6)
    · check_mesh_row cell0 (gapPair_doubled_eq D cell0_ok hs (p := 1) (by decide) 38 18)
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨13, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell0 (gapBin_fixed hP cell0_ok hs.1 (by decide) hbranch (i := 0) (by decide))
      · have hbranch := hchoices ((⟨13, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell0 (gapBin_fixed hP cell0_ok hs.1 (by decide) hbranch (i := 13) (by decide))
      · check_mesh_row cell0 (gapBin_le_site hP hs.1 cell0_ok 38)
      · have hbranch := hchoices ((⟨20, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
        check_mesh_row cell0 (gapWindow_diverging hP cell0_ok hs.1 (by decide) hbranch)
      · check_mesh_row cell0 (gapPair_tripled_eq D cell0_ok hs 26 12)
      · check_mesh_row cell0 (gapPair_tripled_eq D cell0_ok hs 32 6)
      · check_mesh_row cell0 (gapPair_doubled_eq D cell0_ok hs (p := 1) (by decide) 32 31)
      · check_mesh_row cell0 (gapPair_doubled_eq D cell0_ok hs (p := 1) (by decide) 37 26)
      · check_mesh_row cell0 (gapPair_doubled_eq D cell0_ok hs (p := 1) (by decide) 38 20)
      · check_mesh_row cell0 (gapPair_doubled_eq D cell0_ok hs (p := 1) (by decide) 38 25)
      · check_mesh_row cell0 (gapPrefix_lev hP h60060 cell0_ok hs 2
          (t := ⟨3914, 2920⟩) (nlo := ⟨4400, 182⟩) (nhi := ⟨70400, 2920⟩) (cap := ⟨170035, 3207257⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      · check_mesh_row cell0 (gapWindow_power_eq D cell0_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 8)
      · check_mesh_row cell0 (gapWindow_power_eq D cell0_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 14)
      · check_mesh_row cell0 (gapWindow_power_eq D cell0_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 19)
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · check_mesh_row cell0 (gapBin_translate hP hs.1 cell0_ok (i := 9) (by decide))
      · check_mesh_row cell0 (gapBin_translate hP hs.1 cell0_ok (i := 10) (by decide))
      · check_mesh_row cell0 (gapBin_translate hP hs.1 cell0_ok (i := 11) (by decide))
      · check_mesh_row cell0 (gapBin_le_site hP hs.1 cell0_ok 38)
      · check_mesh_row cell0 (gapPrefix_lev hP h60060 cell0_ok hs 7
          (t := ⟨38089, 17525⟩) (nlo := ⟨4400, 182⟩) (nhi := ⟨70400, 2920⟩) (cap := ⟨20563, 140207⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      · have hbranch := hchoices ((⟨20, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
        check_mesh_row cell0 (gapWindow_diverging hP cell0_ok hs.1 (by decide) hbranch)
      · check_mesh_row cell0 (gapPair_doubled_eq D cell0_ok hs (p := 1) (by decide) 32 31)
      · check_mesh_row cell0 (gapPair_doubled_eq D cell0_ok hs (p := 1) (by decide) 37 26)
      · check_mesh_row cell0 (gapPair_doubled_eq D cell0_ok hs (p := 1) (by decide) 38 25)
      · check_mesh_row cell0 (gapPrefix_lev hP h60060 cell0_ok hs 2
          (t := ⟨3914, 2920⟩) (nlo := ⟨4400, 182⟩) (nhi := ⟨70400, 2920⟩) (cap := ⟨170035, 3207257⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      · check_mesh_row cell0 (gapWindow_power_eq D cell0_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 8)
      · check_mesh_row cell0 (gapWindow_power_eq D cell0_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 19)
      · have hbranch := hchoices ((⟨13, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
        check_mesh_row cell0 (gapGrowth_doubled_eq D cell0_ok hs (p := 1) (i := 13) (j := 11) (k := 3) (by decide) (by decide +kernel) hg)

set_option maxHeartbeats 8000000 in
theorem gap_rows_1 (D : Caps U S P a)
    (hlo : (cell1.lo : ℝ) ≤ a) (hhi : a ≤ (cell1.hi : ℝ)) : GapRowsHold cell1 tree1 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell1_ok hlo hhi
  simp only [GapRowsHold, tree1, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell1 (gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 12) (by decide))
    · check_mesh_row cell1 (gapBin_le_site hP hs.1 cell1_ok 37)
    · check_mesh_row cell1 (gapPair_tripled_eq D cell1_ok hs 19 13)
    · check_mesh_row cell1 (gapPair_tripled_eq D cell1_ok hs 25 11)
    · check_mesh_row cell1 (gapPair_tripled_eq D cell1_ok hs 31 5)
    · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 31 30)
    · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 36 25)
    · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 37 19)
    · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell1 (gapWindow_power_eq D cell1_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7)
    · check_mesh_row cell1 (gapWindow_power_eq D cell1_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13)
    · check_mesh_row cell1 (gapWindow_power_eq D cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
    · check_mesh_row cell1 (gapDonor_tripled_eq D cell1_ok hs (i := 0) (j := 1) (h := 3) (k := 19)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell1 (gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 6) (by decide))
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell1 (gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 18) (by decide))
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell1 (gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 25) (by decide))
      · check_mesh_row cell1 (gapPair_tripled_eq D cell1_ok hs 31 5)
      · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell1 (gapWindow_power_eq D cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 17)
      · check_mesh_row cell1 (gapWindow_power_eq D cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
      · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
        check_mesh_row cell1 (gapGrowth_doubled_eq D cell1_ok hs (p := 1) (i := 12) (j := 11) (k := 3) (by decide) (by decide +kernel) hg)
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell1 (gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 5) (by decide))
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell1 (gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 6) (by decide))
        · check_mesh_row cell1 (gapBin_translate hP hs.1 cell1_ok (i := 11) (by decide))
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell1 (gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 17) (by decide))
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell1 (gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 18) (by decide))
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell1 (gapBin_fixed hP cell1_ok hs.1 (by decide) hbranch (i := 19) (by decide))
        · check_mesh_row cell1 (gapBin_le_site hP hs.1 cell1_ok 37)
        · check_mesh_row cell1 (gapPair_tripled_eq D cell1_ok hs 31 5)
        · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 37 18)
        · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell1 (gapWindow_power_eq D cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 16)
        · check_mesh_row cell1 (gapWindow_power_eq D cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
          check_mesh_row cell1 (gapGrowth_doubled_eq D cell1_ok hs (p := 1) (i := 12) (j := 11) (k := 3) (by decide) (by decide +kernel) hg)
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell1 (gapGrowth_doubled_eq D cell1_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg)
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · check_mesh_row cell1 (gapBin_translate hP hs.1 cell1_ok (i := 8) (by decide))
        · check_mesh_row cell1 (gapBin_translate hP hs.1 cell1_ok (i := 9) (by decide))
        · check_mesh_row cell1 (gapBin_translate hP hs.1 cell1_ok (i := 10) (by decide))
        · check_mesh_row cell1 (gapBin_translate hP hs.1 cell1_ok (i := 11) (by decide))
        · check_mesh_row cell1 (gapBin_le_site hP hs.1 cell1_ok 37)
        · check_mesh_row cell1 (gapPrefix_lev hP h60060 cell1_ok hs 6
            (t := ⟨263, 121⟩) (nlo := ⟨14080, 586⟩) (nhi := ⟨4400, 182⟩) (cap := ⟨141, 975⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          check_mesh_row cell1 (gapWindow_diverging hP cell1_ok hs.1 (by decide) hbranch)
        · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell1 (gapPair_doubled_eq D cell1_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell1 (gapPrefix_lev hP h60060 cell1_ok hs 1
            (t := ⟨242, 182⟩) (nlo := ⟨14080, 586⟩) (nhi := ⟨4400, 182⟩) (cap := ⟨59, 1097⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · check_mesh_row cell1 (gapWindow_power_eq D cell1_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7)
        · check_mesh_row cell1 (gapWindow_power_eq D cell1_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
          check_mesh_row cell1 (gapGrowth_doubled_eq D cell1_ok hs (p := 1) (i := 12) (j := 11) (k := 3) (by decide) (by decide +kernel) hg)

set_option maxHeartbeats 8000000 in
theorem gap_rows_2 (D : Caps U S P a)
    (hlo : (cell2.lo : ℝ) ≤ a) (hhi : a ≤ (cell2.hi : ℝ)) : GapRowsHold cell2 tree2 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell2_ok hlo hhi
  simp only [GapRowsHold, tree2, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 18) (by decide))
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 19) (by decide))
    · check_mesh_row cell2 (gapPair_tripled_eq D cell2_ok hs 25 11)
    · check_mesh_row cell2 (gapPair_tripled_eq D cell2_ok hs 31 5)
    · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 37 17)
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨12, 2, 8⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 0) (by decide))
      · have hbranch := hchoices ((⟨12, 2, 8⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 6) (by decide))
      · have hbranch := hchoices ((⟨12, 2, 8⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 7) (by decide))
      · have hbranch := hchoices ((⟨12, 2, 8⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 12) (by decide))
      · check_mesh_row cell2 (gapBin_le_site hP hs.1 cell2_ok 37)
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
        check_mesh_row cell2 (gapWindow_diverging hP cell2_ok hs.1 (by decide) hbranch)
      · check_mesh_row cell2 (gapPair_tripled_eq D cell2_ok hs 25 11)
      · check_mesh_row cell2 (gapPair_tripled_eq D cell2_ok hs 30 6)
      · check_mesh_row cell2 (gapPair_tripled_eq D cell2_ok hs 31 5)
      · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 36 25)
      · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 37 19)
      · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell2 (gapWindow_power_eq D cell2_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13)
      · check_mesh_row cell2 (gapWindow_power_eq D cell2_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · check_mesh_row cell2 (gapBin_translate hP hs.1 cell2_ok (i := 18) (by decide))
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 24) (by decide))
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 25) (by decide))
        · check_mesh_row cell2 (gapPair_tripled_eq D cell2_ok hs 31 5)
        · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 37 23)
        · check_mesh_row cell2 (gapWindow_power_eq D cell2_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11)
        · check_mesh_row cell2 (gapWindow_power_eq D cell2_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
      · constructor
        · intro r hr hchoices
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
            check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 5) (by decide))
          · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
            check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 6) (by decide))
          · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
            check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 7) (by decide))
          · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
            check_mesh_row cell2 (gapBin_fixed hP cell2_ok hs.1 (by decide) hbranch (i := 12) (by decide))
          · check_mesh_row cell2 (gapBin_le_site hP hs.1 cell2_ok 37)
          · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
            check_mesh_row cell2 (gapWindow_diverging hP cell2_ok hs.1 (by decide) hbranch)
          · check_mesh_row cell2 (gapPair_tripled_eq D cell2_ok hs 31 5)
          · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 31 30)
          · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 36 25)
          · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 37 19)
          · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 37 24)
          · check_mesh_row cell2 (gapWindow_power_eq D cell2_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11)
          · check_mesh_row cell2 (gapWindow_power_eq D cell2_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13)
          · check_mesh_row cell2 (gapWindow_power_eq D cell2_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
          · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
            have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
            check_mesh_row cell2 (gapGrowth_doubled_eq D cell2_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg)
        · intro r hr hchoices
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · check_mesh_row cell2 (gapBin_translate hP hs.1 cell2_ok (i := 8) (by decide))
          · check_mesh_row cell2 (gapBin_translate hP hs.1 cell2_ok (i := 9) (by decide))
          · check_mesh_row cell2 (gapBin_translate hP hs.1 cell2_ok (i := 10) (by decide))
          · check_mesh_row cell2 (gapBin_translate hP hs.1 cell2_ok (i := 11) (by decide))
          · check_mesh_row cell2 (gapBin_le_site hP hs.1 cell2_ok 37)
          · check_mesh_row cell2 (gapPrefix_lev hP h60060 cell2_ok hs 6
              (t := ⟨7531, 3521⟩) (nlo := ⟨35200, 1470⟩) (nhi := ⟨14080, 586⟩) (cap := ⟨4009, 28175⟩)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
          · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
            check_mesh_row cell2 (gapWindow_diverging hP cell2_ok hs.1 (by decide) hbranch)
          · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 31 30)
          · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 36 25)
          · check_mesh_row cell2 (gapPair_doubled_eq D cell2_ok hs (p := 1) (by decide) 37 24)
          · check_mesh_row cell2 (gapPrefix_lev hP h60060 cell2_ok hs 1
              (t := ⟨766, 586⟩) (nlo := ⟨35200, 1470⟩) (nhi := ⟨14080, 586⟩) (cap := ⟨179, 3521⟩)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
          · check_mesh_row cell2 (gapWindow_power_eq D cell2_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7)
          · check_mesh_row cell2 (gapWindow_power_eq D cell2_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
          · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
            have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
            check_mesh_row cell2 (gapGrowth_doubled_eq D cell2_ok hs (p := 1) (i := 12) (j := 11) (k := 3) (by decide) (by decide +kernel) hg)

set_option maxHeartbeats 8000000 in
theorem gap_rows_3 (D : Caps U S P a)
    (hlo : (cell3.lo : ℝ) ≤ a) (hhi : a ≤ (cell3.hi : ℝ)) : GapRowsHold cell3 tree3 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell3_ok hlo hhi
  simp only [GapRowsHold, tree3, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell3 (gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 12) (by decide))
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell3 (gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 25) (by decide))
    · check_mesh_row cell3 (gapPair_tripled_eq D cell3_ok hs 31 5)
    · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell3 (gapWindow_power_eq D cell3_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11)
    · check_mesh_row cell3 (gapWindow_power_eq D cell3_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell3 (gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 11) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell3 (gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 18) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell3 (gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 19) (by decide))
      · check_mesh_row cell3 (gapBin_le_site hP hs.1 cell3_ok 37)
      · check_mesh_row cell3 (gapPair_tripled_eq D cell3_ok hs 31 5)
      · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 31 30)
      · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 36 25)
      · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 37 17)
      · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell3 (gapWindow_power_eq D cell3_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 10)
      · check_mesh_row cell3 (gapWindow_power_eq D cell3_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11)
      · check_mesh_row cell3 (gapWindow_power_eq D cell3_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 17)
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
        check_mesh_row cell3 (gapGrowth_doubled_eq D cell3_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg)
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell3 (gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 5) (by decide))
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell3 (gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 6) (by decide))
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell3 (gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 7) (by decide))
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell3 (gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 11) (by decide))
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell3 (gapBin_fixed hP cell3_ok hs.1 (by decide) hbranch (i := 12) (by decide))
        · check_mesh_row cell3 (gapBin_le_site hP hs.1 cell3_ok 37)
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          check_mesh_row cell3 (gapWindow_diverging hP cell3_ok hs.1 (by decide) hbranch)
        · check_mesh_row cell3 (gapPair_tripled_eq D cell3_ok hs 31 5)
        · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 37 19)
        · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell3 (gapWindow_power_eq D cell3_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 10)
        · check_mesh_row cell3 (gapWindow_power_eq D cell3_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13)
        · check_mesh_row cell3 (gapWindow_power_eq D cell3_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell3 (gapGrowth_doubled_eq D cell3_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg)
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · check_mesh_row cell3 (gapBin_translate hP hs.1 cell3_ok (i := 8) (by decide))
        · check_mesh_row cell3 (gapBin_translate hP hs.1 cell3_ok (i := 9) (by decide))
        · check_mesh_row cell3 (gapBin_translate hP hs.1 cell3_ok (i := 10) (by decide))
        · check_mesh_row cell3 (gapBin_translate hP hs.1 cell3_ok (i := 11) (by decide))
        · check_mesh_row cell3 (gapBin_le_site hP hs.1 cell3_ok 37)
        · check_mesh_row cell3 (gapPrefix_lev hP h60060 cell3_ok hs 6
            (t := ⟨18719, 8825⟩) (nlo := ⟨70400, 2948⟩) (nhi := ⟨35200, 1470⟩) (cap := ⟨9893, 70607⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · check_mesh_row cell3 (gapPrefix_lev hP h60060 cell3_ok hs 7
            (t := ⟨3365, 1470⟩) (nlo := ⟨70400, 2948⟩) (nhi := ⟨35200, 1470⟩) (cap := ⟨39706969, 242926823⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          check_mesh_row cell3 (gapWindow_diverging hP cell3_ok hs.1 (by decide) hbranch)
        · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell3 (gapPair_doubled_eq D cell3_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell3 (gapPrefix_lev hP h60060 cell3_ok hs 1
            (t := ⟨1894, 1470⟩) (nlo := ⟨70400, 2948⟩) (nhi := ⟨35200, 1470⟩) (cap := ⟨289, 5883⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · check_mesh_row cell3 (gapWindow_power_eq D cell3_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨12, 1, 7⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 3) hbranch (by decide) (by decide)
          check_mesh_row cell3 (gapGrowth_doubled_eq D cell3_ok hs (p := 1) (i := 12) (j := 11) (k := 3) (by decide) (by decide +kernel) hg)

set_option maxHeartbeats 8000000 in
theorem gap_rows_4 (D : Caps U S P a)
    (hlo : (cell4.lo : ℝ) ≤ a) (hhi : a ≤ (cell4.hi : ℝ)) : GapRowsHold cell4 tree4 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell4_ok hlo hhi
  simp only [GapRowsHold, tree4, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell4 (gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 12) (by decide))
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell4 (gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 25) (by decide))
    · check_mesh_row cell4 (gapPair_tripled_eq D cell4_ok hs 31 5)
    · check_mesh_row cell4 (gapPair_doubled_eq D cell4_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell4 (gapWindow_power_eq D cell4_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11)
    · check_mesh_row cell4 (gapWindow_power_eq D cell4_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell4 (gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 12) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell4 (gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 17) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell4 (gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 18) (by decide))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell4 (gapBin_fixed hP cell4_ok hs.1 (by decide) hbranch (i := 19) (by decide))
      · check_mesh_row cell4 (gapBin_le_site hP hs.1 cell4_ok 37)
      · check_mesh_row cell4 (gapPair_tripled_eq D cell4_ok hs 31 5)
      · check_mesh_row cell4 (gapPair_doubled_eq D cell4_ok hs (p := 1) (by decide) 31 30)
      · check_mesh_row cell4 (gapPair_doubled_eq D cell4_ok hs (p := 1) (by decide) 36 25)
      · check_mesh_row cell4 (gapPair_doubled_eq D cell4_ok hs (p := 1) (by decide) 37 18)
      · check_mesh_row cell4 (gapPair_doubled_eq D cell4_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell4 (gapWindow_power_eq D cell4_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 10)
      · check_mesh_row cell4 (gapWindow_power_eq D cell4_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 11)
      · check_mesh_row cell4 (gapWindow_power_eq D cell4_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 16)
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
        check_mesh_row cell4 (gapGrowth_doubled_eq D cell4_ok hs (p := 1) (i := 25) (j := 4) (k := 2) (by decide) (by decide +kernel) hg)
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · check_mesh_row cell4 (gapBin_le_site hP hs.1 cell4_ok 37)
      · check_mesh_row cell4 (gapPrefix_lev hP h60060 cell4_ok hs 6
          (t := ⟨12407, 5897⟩) (nlo := ⟨17600, 738⟩) (nhi := ⟨70400, 2948⟩) (cap := ⟨6509, 47183⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      · check_mesh_row cell4 (gapPrefix_lev hP h60060 cell4_ok hs 7
          (t := ⟨6695, 2948⟩) (nlo := ⟨17600, 738⟩) (nhi := ⟨70400, 2948⟩) (cap := ⟨19543381, 122041415⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
        check_mesh_row cell4 (gapWindow_diverging hP cell4_ok hs.1 (by decide) hbranch)
      · check_mesh_row cell4 (gapPair_doubled_eq D cell4_ok hs (p := 1) (by decide) 31 30)
      · check_mesh_row cell4 (gapPair_doubled_eq D cell4_ok hs (p := 1) (by decide) 36 25)
      · check_mesh_row cell4 (gapPair_doubled_eq D cell4_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell4 (gapWindow_power_eq D cell4_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
      · check_mesh_row cell4 (gapWindow_power_eq D cell4_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)

end Erdos361.Reciprocal.TenMesh
