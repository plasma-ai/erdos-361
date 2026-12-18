module

public import Erdos361.Exact.TenSideMidMeshRows
public import Erdos361.Certificates.Row3Gap.Data
import Erdos361.UpperBound.Rows.Row3.PurePower
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical witnesses for the order-ten switch, cells 10 to 14 -/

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
  norm_num [cell10, cell11, cell12, cell13, cell14,
    List.map, List.sum, siteCap, pureCap, edge, nlo, Certificates.Row3Lower.cut,
    gapWindow, gapSpan, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ,
    Certificates.Row3Caps.beta, Certificates.NQ.val, Certificates.NQ.den, max_def] at bound ⊢
  linarith only [bound]))

set_option maxHeartbeats 8000000 in
theorem gap_rows_10 (D : Caps U S P a)
    (hlo : (cell10.lo : ℝ) ≤ a) (hhi : a ≤ (cell10.hi : ℝ)) : GapRowsHold cell10 tree10 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell10_ok hlo hhi
  simp only [GapRowsHold, tree10, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell10 (gapBin_fixed hP cell10_ok hs.1 (by decide) hbranch (i := 0) (by decide))
    · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell10 (gapBin_fixed hP cell10_ok hs.1 (by decide) hbranch (i := 25) (by decide))
    · check_mesh_row cell10 (gapPair_tripled_eq D cell10_ok hs 31 6)
    · check_mesh_row cell10 (gapPair_doubled_eq D cell10_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell10 (gapWindow_power_eq D cell10_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
    · check_mesh_row cell10 (gapWindow_power_eq D cell10_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell10 (gapBin_fixed hP cell10_ok hs.1 (by decide) hbranch (i := 0) (by decide))
      · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell10 (gapBin_fixed hP cell10_ok hs.1 (by decide) hbranch (i := 1) (by decide))
      · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell10 (gapBin_fixed hP cell10_ok hs.1 (by decide) hbranch (i := 6) (by decide))
      · check_mesh_row cell10 (gapBin_le_site hP hs.1 cell10_ok 37)
      · check_mesh_row cell10 (gapWindow_power_eq D cell10_ok hs (p := 2) (h := 8) (by decide) (by decide) (by decide) 13)
      · check_mesh_row cell10 (gapPair_tripled_eq D cell10_ok hs 19 18)
      · check_mesh_row cell10 (gapPair_tripled_eq D cell10_ok hs 31 6)
      · check_mesh_row cell10 (gapPair_doubled_eq D cell10_ok hs (p := 1) (by decide) 31 30)
      · check_mesh_row cell10 (gapPair_doubled_eq D cell10_ok hs (p := 1) (by decide) 36 25)
      · check_mesh_row cell10 (gapPair_doubled_eq D cell10_ok hs (p := 1) (by decide) 37 19)
      · check_mesh_row cell10 (gapPair_doubled_eq D cell10_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell10 (gapWindow_power_eq D cell10_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
        check_mesh_row cell10 (gapGrowth_doubled_eq D cell10_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg)
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · check_mesh_row cell10 (gapBin_le_site hP hs.1 cell10_ok 0)
      · check_mesh_row cell10 (gapBin_le_site hP hs.1 cell10_ok 37)
      · check_mesh_row cell10 (gapPrefix_lev hP h60060 cell10_ok hs 7
          (t := ⟨50955, 23308⟩) (nlo := ⟨100000, 4242⟩) (nhi := ⟨50000, 2118⟩) (cap := ⟨13823, 93235⟩)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      · check_mesh_row cell10 (gapPair_tripled_eq D cell10_ok hs 19 18)
      · check_mesh_row cell10 (gapPair_doubled_eq D cell10_ok hs (p := 1) (by decide) 31 30)
      · check_mesh_row cell10 (gapPair_doubled_eq D cell10_ok hs (p := 1) (by decide) 36 25)
      · check_mesh_row cell10 (gapPair_doubled_eq D cell10_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell10 (gapWindow_power_eq D cell10_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
      · check_mesh_row cell10 (gapWindow_power_eq D cell10_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13)
      · check_mesh_row cell10 (gapWindow_power_eq D cell10_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
      · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), false) (by decide)
        have hg := gapGrowth_diverging (k := 4) hbranch (by decide) (by decide)
        check_mesh_row cell10 (gapGrowth_doubled_eq D cell10_ok hs (p := 1) (i := 6) (j := 19) (k := 4) (by decide) (by decide +kernel) hg)

set_option maxHeartbeats 8000000 in
theorem gap_rows_11 (D : Caps U S P a)
    (hlo : (cell11.lo : ℝ) ≤ a) (hhi : a ≤ (cell11.hi : ℝ)) : GapRowsHold cell11 tree11 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell11_ok hlo hhi
  simp only [GapRowsHold, tree11, Tree.rowsHold]
  constructor
  · intro r hr hchoices
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell11 (gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 0) (by decide))
    · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), true) (by decide)
      check_mesh_row cell11 (gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 19) (by decide))
    · check_mesh_row cell11 (gapBin_le_site hP hs.1 cell11_ok 37)
    · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 31 30)
    · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 36 25)
    · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 37 24)
    · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 6)
    · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
    · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
  · constructor
    · intro r hr hchoices
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell11 (gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 0) (by decide))
      · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), true) (by decide)
        check_mesh_row cell11 (gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 25) (by decide))
      · check_mesh_row cell11 (gapPair_tripled_eq D cell11_ok hs 31 6)
      · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 37 24)
      · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
      · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
    · constructor
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell11 (gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 0) (by decide))
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell11 (gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 1) (by decide))
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), true) (by decide)
          check_mesh_row cell11 (gapBin_fixed hP cell11_ok hs.1 (by decide) hbranch (i := 6) (by decide))
        · check_mesh_row cell11 (gapBin_translate hP hs.1 cell11_ok (i := 14) (by decide))
        · check_mesh_row cell11 (gapBin_translate hP hs.1 cell11_ok (i := 20) (by decide))
        · check_mesh_row cell11 (gapBin_le_site hP hs.1 cell11_ok 37)
        · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 2) (h := 8) (by decide) (by decide) (by decide) 13)
        · check_mesh_row cell11 (gapPair_tripled_eq D cell11_ok hs 31 6)
        · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 37 19)
        · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 9) (by decide) (by decide) (by decide) 7)
        · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
        · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell11 (gapGrowth_doubled_eq D cell11_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg)
        · have hbranch := hchoices ((⟨25, 1, 4⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell11 (gapGrowth_doubled_eq D cell11_ok hs (p := 1) (i := 25) (j := 5) (k := 2) (by decide) (by decide +kernel) hg)
      · intro r hr hchoices
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · check_mesh_row cell11 (gapBin_le_site hP hs.1 cell11_ok 0)
        · check_mesh_row cell11 (gapBin_translate hP hs.1 cell11_ok (i := 14) (by decide))
        · check_mesh_row cell11 (gapBin_translate hP hs.1 cell11_ok (i := 20) (by decide))
        · check_mesh_row cell11 (gapBin_le_site hP hs.1 cell11_ok 37)
        · check_mesh_row cell11 (gapPrefix_lev hP h60060 cell11_ok hs 7
            (t := ⟨101635, 46672⟩) (nlo := ⟨100000, 4252⟩) (nhi := ⟨100000, 4242⟩) (cap := ⟨27481, 186691⟩)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 31 30)
        · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 36 25)
        · check_mesh_row cell11 (gapPair_doubled_eq D cell11_ok hs (p := 1) (by decide) 37 24)
        · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 8) (by decide) (by decide) (by decide) 12)
        · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 13)
        · check_mesh_row cell11 (gapWindow_power_eq D cell11_ok hs (p := 1) (h := 6) (by decide) (by decide) (by decide) 18)
        · have hbranch := hchoices ((⟨19, 2, 6⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 2) hbranch (by decide) (by decide)
          check_mesh_row cell11 (gapGrowth_doubled_eq D cell11_ok hs (p := 2) (i := 19) (j := 20) (k := 2) (by decide) (by decide +kernel) hg)
        · have hbranch := hchoices ((⟨6, 1, 12⟩ : Certificates.Row3Lower.Power), false) (by decide)
          have hg := gapGrowth_diverging (k := 4) hbranch (by decide) (by decide)
          check_mesh_row cell11 (gapGrowth_doubled_eq D cell11_ok hs (p := 1) (i := 6) (j := 19) (k := 4) (by decide) (by decide +kernel) hg)

set_option maxHeartbeats 8000000 in
theorem gap_rows_12 (D : Caps U S P a)
    (hlo : (cell12.lo : ℝ) ≤ a) (hhi : a ≤ (cell12.hi : ℝ)) : GapRowsHold cell12 tree12 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell12_ok hlo hhi
  simp only [GapRowsHold, tree12, Tree.rowsHold]
  intro r hr hchoices
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_mesh_row cell12 (gapBin_le_site hP hs.1 cell12_ok 36)
  · check_mesh_row cell12 (gapPrefix_lev hP h60060 cell12_ok hs 6
      (t := ⟨101085, 46782⟩) (nlo := ⟨100000, 4262⟩) (nhi := ⟨100000, 4252⟩) (cap := ⟨27151, 187131⟩)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · check_mesh_row cell12 (gapPair_tripled_eq D cell12_ok hs 18 17)
  · check_mesh_row cell12 (gapPair_tripled_eq D cell12_ok hs 24 11)
  · check_mesh_row cell12 (gapPair_tripled_eq D cell12_ok hs 30 5)
  · check_mesh_row cell12 (gapPair_doubled_eq D cell12_ok hs (p := 1) (by decide) 30 29)
  · check_mesh_row cell12 (gapPair_doubled_eq D cell12_ok hs (p := 1) (by decide) 35 24)
  · check_mesh_row cell12 (gapPair_doubled_eq D cell12_ok hs (p := 1) (by decide) 36 18)
  · check_mesh_row cell12 (gapPair_doubled_eq D cell12_ok hs (p := 1) (by decide) 36 23)
  · check_mesh_row cell12 (gapWindow_power_eq D cell12_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 12)

set_option maxHeartbeats 8000000 in
theorem gap_rows_13 (D : Caps U S P a)
    (hlo : (cell13.lo : ℝ) ≤ a) (hhi : a ≤ (cell13.hi : ℝ)) : GapRowsHold cell13 tree13 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell13_ok hlo hhi
  simp only [GapRowsHold, tree13, Tree.rowsHold]
  intro r hr hchoices
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_mesh_row cell13 (gapBin_le_site hP hs.1 cell13_ok 36)
  · check_mesh_row cell13 (gapPrefix_lev hP h60060 cell13_ok hs 6
      (t := ⟨100535, 46892⟩) (nlo := ⟨100000, 4272⟩) (nhi := ⟨100000, 4262⟩) (cap := ⟨26821, 187571⟩)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · check_mesh_row cell13 (gapPair_tripled_eq D cell13_ok hs 18 17)
  · check_mesh_row cell13 (gapPair_tripled_eq D cell13_ok hs 24 11)
  · check_mesh_row cell13 (gapPair_tripled_eq D cell13_ok hs 30 5)
  · check_mesh_row cell13 (gapPair_doubled_eq D cell13_ok hs (p := 1) (by decide) 30 29)
  · check_mesh_row cell13 (gapPair_doubled_eq D cell13_ok hs (p := 1) (by decide) 35 24)
  · check_mesh_row cell13 (gapPair_doubled_eq D cell13_ok hs (p := 1) (by decide) 36 18)
  · check_mesh_row cell13 (gapPair_doubled_eq D cell13_ok hs (p := 1) (by decide) 36 23)
  · check_mesh_row cell13 (gapWindow_power_eq D cell13_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 12)

set_option maxHeartbeats 8000000 in
theorem gap_rows_14 (D : Caps U S P a)
    (hlo : (cell14.lo : ℝ) ≤ a) (hhi : a ≤ (cell14.hi : ℝ)) : GapRowsHold cell14 tree14 P a := by
  have hP := D.hP
  have h60060 := D.hS.mono fun _ h => h.1
  have hs := gapScale_of_cell cell14_ok hlo hhi
  simp only [GapRowsHold, tree14, Tree.rowsHold]
  intro r hr hchoices
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_mesh_row cell14 (gapBin_le_site hP hs.1 cell14_ok 36)
  · check_mesh_row cell14 (gapPrefix_lev hP h60060 cell14_ok hs 6
      (t := ⟨99985, 47002⟩) (nlo := ⟨100000, 4282⟩) (nhi := ⟨100000, 4272⟩) (cap := ⟨26491, 188011⟩)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · check_mesh_row cell14 (gapPair_tripled_eq D cell14_ok hs 18 17)
  · check_mesh_row cell14 (gapPair_tripled_eq D cell14_ok hs 24 11)
  · check_mesh_row cell14 (gapPair_tripled_eq D cell14_ok hs 30 5)
  · check_mesh_row cell14 (gapPair_doubled_eq D cell14_ok hs (p := 1) (by decide) 30 29)
  · check_mesh_row cell14 (gapPair_doubled_eq D cell14_ok hs (p := 1) (by decide) 35 24)
  · check_mesh_row cell14 (gapPair_doubled_eq D cell14_ok hs (p := 1) (by decide) 36 18)
  · check_mesh_row cell14 (gapPair_doubled_eq D cell14_ok hs (p := 1) (by decide) 36 23)
  · check_mesh_row cell14 (gapWindow_power_eq D cell14_ok hs (p := 1) (h := 7) (by decide) (by decide) (by decide) 12)

end Erdos361.Reciprocal.TenMesh
