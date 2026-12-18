module

public import Erdos361.UpperBound.Rows.Row0.Window.WindowScan

@[expose] public section

namespace Erdos361.Row0

open Certificates.T4Receivers (maskSet)

set_option maxHeartbeats 8000000

theorem scan_16_3_6 : scanWindow 16 3 6 = [(8, 515), (8, 32771)] := by
  decide +kernel

theorem covers_16_3_6 : CoversScan 16 3 6 := by
  intro b m hm
  rw [scan_16_3_6] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show maskSet 16 515 = {0, 1, 9} by decide +kernel]
    exact cover_case_00
  · rw [show maskSet 16 32771 = {0, 1, 15} by decide +kernel]
    exact cover_case_01

theorem scan_18_3_7 : scanWindow 18 3 7 = [] := by
  decide +kernel

theorem covers_18_3_7 : CoversScan 18 3 7 := by
  intro b m hm
  rw [scan_18_3_7] at hm
  exact (List.not_mem_nil hm).elim

theorem scan_18_4_5 : scanWindow 18 4 5 = [(6, 8323), (6, 196611), (6, 2193), (6, 9249), (6, 133153), (12, 131079), (12, 8323), (12, 8481), (12, 133153), (12, 18561)] := by
  decide +kernel

theorem covers_18_4_5 : CoversScan 18 4 5 := by
  intro b m hm
  rw [scan_18_4_5] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show maskSet 18 8323 = {0, 1, 7, 13} by decide +kernel]
    exact cover_case_03
  · rw [show maskSet 18 196611 = {0, 1, 16, 17} by decide +kernel]
    exact cover_case_05
  · rw [show maskSet 18 2193 = {0, 4, 7, 11} by decide +kernel]
    exact cover_case_06
  · rw [show maskSet 18 9249 = {0, 5, 10, 13} by decide +kernel]
    exact cover_case_08
  · rw [show maskSet 18 133153 = {0, 5, 11, 17} by decide +kernel]
    exact cover_case_09
  · rw [show maskSet 18 131079 = {0, 1, 2, 17} by decide +kernel]
    exact cover_case_02
  · rw [show maskSet 18 8323 = {0, 1, 7, 13} by decide +kernel]
    exact cover_case_04
  · rw [show maskSet 18 8481 = {0, 5, 8, 13} by decide +kernel]
    exact cover_case_07
  · rw [show maskSet 18 133153 = {0, 5, 11, 17} by decide +kernel]
    exact cover_case_10
  · rw [show maskSet 18 18561 = {0, 7, 11, 14} by decide +kernel]
    exact cover_case_11

theorem scan_24_3_9 : scanWindow 24 3 9 = [(12, 8195), (12, 8388611), (12, 131105), (12, 524321), (12, 131201), (12, 524417), (12, 10241), (12, 8390657)] := by
  decide +kernel

theorem covers_24_3_9 : CoversScan 24 3 9 := by
  intro b m hm
  rw [scan_24_3_9] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show maskSet 24 8195 = {0, 1, 13} by decide +kernel]
    exact cover_case_12
  · rw [show maskSet 24 8388611 = {0, 1, 23} by decide +kernel]
    exact cover_case_13
  · rw [show maskSet 24 131105 = {0, 5, 17} by decide +kernel]
    exact cover_case_14
  · rw [show maskSet 24 524321 = {0, 5, 19} by decide +kernel]
    exact cover_case_15
  · rw [show maskSet 24 131201 = {0, 7, 17} by decide +kernel]
    exact cover_case_16
  · rw [show maskSet 24 524417 = {0, 7, 19} by decide +kernel]
    exact cover_case_17
  · rw [show maskSet 24 10241 = {0, 11, 13} by decide +kernel]
    exact cover_case_18
  · rw [show maskSet 24 8390657 = {0, 11, 23} by decide +kernel]
    exact cover_case_19

theorem scan_24_4_7 : scanWindow 24 4 7 = [] := by
  decide +kernel

theorem covers_24_4_7 : CoversScan 24 4 7 := by
  intro b m hm
  rw [scan_24_4_7] at hm
  exact (List.not_mem_nil hm).elim

theorem scan_27_3_10 : scanWindow 27 3 10 = [(12, 16387), (12, 67108867), (15, 67108867), (21, 7), (24, 7), (24, 16387)] := by
  decide +kernel

theorem covers_27_3_10 : CoversScan 27 3 10 := by
  intro b m hm
  rw [scan_27_3_10] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show maskSet 27 16387 = {0, 1, 14} by decide +kernel]
    exact cover_case_22
  · rw [show maskSet 27 67108867 = {0, 1, 26} by decide +kernel]
    exact cover_case_24
  · rw [show maskSet 27 67108867 = {0, 1, 26} by decide +kernel]
    exact cover_case_25
  · rw [show maskSet 27 7 = {0, 1, 2} by decide +kernel]
    exact cover_case_20
  · rw [show maskSet 27 7 = {0, 1, 2} by decide +kernel]
    exact cover_case_21
  · rw [show maskSet 27 16387 = {0, 1, 14} by decide +kernel]
    exact cover_case_23

theorem scan_27_4_7 : scanWindow 27 4 7 = [(9, 525315), (9, 24579), (9, 100663299), (12, 49155), (12, 100663299), (15, 67108871), (18, 67108871), (18, 525315), (21, 24579), (24, 15)] := by
  decide +kernel

theorem covers_27_4_7 : CoversScan 27 4 7 := by
  intro b m hm
  rw [scan_27_4_7] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show maskSet 27 525315 = {0, 1, 10, 19} by decide +kernel]
    exact cover_case_29
  · rw [show maskSet 27 24579 = {0, 1, 13, 14} by decide +kernel]
    exact cover_case_31
  · rw [show maskSet 27 100663299 = {0, 1, 25, 26} by decide +kernel]
    exact cover_case_34
  · rw [show maskSet 27 49155 = {0, 1, 14, 15} by decide +kernel]
    exact cover_case_33
  · rw [show maskSet 27 100663299 = {0, 1, 25, 26} by decide +kernel]
    exact cover_case_35
  · rw [show maskSet 27 67108871 = {0, 1, 2, 26} by decide +kernel]
    exact cover_case_27
  · rw [show maskSet 27 67108871 = {0, 1, 2, 26} by decide +kernel]
    exact cover_case_28
  · rw [show maskSet 27 525315 = {0, 1, 10, 19} by decide +kernel]
    exact cover_case_30
  · rw [show maskSet 27 24579 = {0, 1, 13, 14} by decide +kernel]
    exact cover_case_32
  · rw [show maskSet 27 15 = {0, 1, 2, 3} by decide +kernel]
    exact cover_case_26

theorem scan_27_5_6 : scanWindow 27 5 6 = [] := by
  decide +kernel

theorem covers_27_5_6 : CoversScan 27 5 6 := by
  intro b m hm
  rw [scan_27_5_6] at hm
  exact (List.not_mem_nil hm).elim

theorem scan_27_6_5 : scanWindow 27 6 5 = [(6, 125829123), (12, 3162243), (21, 67108895), (24, 57351)] := by
  decide +kernel

theorem covers_27_6_5 : CoversScan 27 6 5 := by
  intro b m hm
  rw [scan_27_6_5] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show maskSet 27 125829123 = {0, 1, 23, 24, 25, 26} by decide +kernel]
    exact cover_case_39
  · rw [show maskSet 27 3162243 = {0, 1, 7, 14, 20, 21} by decide +kernel]
    exact cover_case_38
  · rw [show maskSet 27 67108895 = {0, 1, 2, 3, 4, 26} by decide +kernel]
    exact cover_case_36
  · rw [show maskSet 27 57351 = {0, 1, 2, 13, 14, 15} by decide +kernel]
    exact cover_case_37

theorem scan_27_7_4 : scanWindow 27 7 4 = [(6, 130023427), (9, 1575943), (9, 67166215), (9, 125829127), (9, 8930339), (12, 3162499), (15, 4393027), (18, 100663327), (18, 1575943), (18, 8930339), (18, 3170435), (18, 100691971), (21, 67108927), (24, 122887)] := by
  decide +kernel

theorem covers_27_7_4 : CoversScan 27 7 4 := by
  intro b m hm
  rw [scan_27_7_4] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show maskSet 27 130023427 = {0, 1, 22, 23, 24, 25, 26} by decide +kernel]
    exact cover_case_53
  · rw [show maskSet 27 1575943 = {0, 1, 2, 10, 11, 19, 20} by decide +kernel]
    exact cover_case_42
  · rw [show maskSet 27 67166215 = {0, 1, 2, 13, 14, 15, 26} by decide +kernel]
    exact cover_case_45
  · rw [show maskSet 27 125829127 = {0, 1, 2, 23, 24, 25, 26} by decide +kernel]
    exact cover_case_46
  · rw [show maskSet 27 8930339 = {0, 1, 5, 10, 14, 19, 23} by decide +kernel]
    exact cover_case_47
  · rw [show maskSet 27 3162499 = {0, 1, 7, 8, 14, 20, 21} by decide +kernel]
    exact cover_case_50
  · rw [show maskSet 27 4393027 = {0, 1, 6, 11, 16, 17, 22} by decide +kernel]
    exact cover_case_49
  · rw [show maskSet 27 100663327 = {0, 1, 2, 3, 4, 25, 26} by decide +kernel]
    exact cover_case_41
  · rw [show maskSet 27 1575943 = {0, 1, 2, 10, 11, 19, 20} by decide +kernel]
    exact cover_case_43
  · rw [show maskSet 27 8930339 = {0, 1, 5, 10, 14, 19, 23} by decide +kernel]
    exact cover_case_48
  · rw [show maskSet 27 3170435 = {0, 1, 7, 13, 14, 20, 21} by decide +kernel]
    exact cover_case_51
  · rw [show maskSet 27 100691971 = {0, 1, 12, 13, 14, 25, 26} by decide +kernel]
    exact cover_case_52
  · rw [show maskSet 27 67108927 = {0, 1, 2, 3, 4, 5, 26} by decide +kernel]
    exact cover_case_40
  · rw [show maskSet 27 122887 = {0, 1, 2, 13, 14, 15, 16} by decide +kernel]
    exact cover_case_44

theorem scan_32_3_12 : scanWindow 32 3 12 = [(16, 131075), (16, 2147483651), (28, 7), (28, 65539)] := by
  decide +kernel

theorem covers_32_3_12 : CoversScan 32 3 12 := by
  intro b m hm
  rw [scan_32_3_12] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show maskSet 32 131075 = {0, 1, 17} by decide +kernel]
    exact cover_case_56
  · rw [show maskSet 32 2147483651 = {0, 1, 31} by decide +kernel]
    exact cover_case_57
  · rw [show maskSet 32 7 = {0, 1, 2} by decide +kernel]
    exact cover_case_54
  · rw [show maskSet 32 65539 = {0, 1, 16} by decide +kernel]
    exact cover_case_55

theorem scan_32_4_9 : scanWindow 32 4 9 = [(12, 3221225475), (20, 2147483655), (20, 4196355), (28, 15)] := by
  decide +kernel

theorem covers_32_4_9 : CoversScan 32 4 9 := by
  intro b m hm
  rw [scan_32_4_9] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show maskSet 32 3221225475 = {0, 1, 30, 31} by decide +kernel]
    exact cover_case_61
  · rw [show maskSet 32 2147483655 = {0, 1, 2, 31} by decide +kernel]
    exact cover_case_59
  · rw [show maskSet 32 4196355 = {0, 1, 11, 22} by decide +kernel]
    exact cover_case_60
  · rw [show maskSet 32 15 = {0, 1, 2, 3} by decide +kernel]
    exact cover_case_58

theorem scan_32_7_5 : scanWindow 32 7 5 = [(16, 917519), (16, 3758096399), (16, 138545219), (16, 2153778179)] := by
  decide +kernel

theorem covers_32_7_5 : CoversScan 32 7 5 := by
  intro b m hm
  rw [scan_32_7_5] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show maskSet 32 917519 = {0, 1, 2, 3, 17, 18, 19} by decide +kernel]
    exact cover_case_62
  · rw [show maskSet 32 3758096399 = {0, 1, 2, 3, 29, 30, 31} by decide +kernel]
    exact cover_case_63
  · rw [show maskSet 32 138545219 = {0, 1, 6, 11, 17, 22, 27} by decide +kernel]
    exact cover_case_64
  · rw [show maskSet 32 2153778179 = {0, 1, 10, 11, 21, 22, 31} by decide +kernel]
    exact cover_case_65

end Erdos361.Row0
