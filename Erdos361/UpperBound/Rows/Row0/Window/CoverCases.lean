module

public import Erdos361.UpperBound.Rows.Row0.Window.HalfFiber

/-! # Affine covers for the normalized composite cases of rank at least three -/

@[expose] public section

namespace Erdos361.Row0

def CoveredFrom {e : ℕ} (B : Finset (ZMod e)) (b : ZMod e) (q : ℕ) : Prop :=
  ∀ h : ℕ, q ≤ h → h * B.card + 2 ≤ e + h →
    ∃ K : ℕ, 4 * (K + 2) ≤ 3 * h ∧
      AffineCover B b K (fun α β => α ≠ β ∨ α = 0 ∨ 2 * h * B.card ≤ 2 * e + h)

private theorem of_distinct {e K h : ℕ} {B : Finset (ZMod e)} {b : ZMod e}
    (hc : AffineCover B b K (fun α β => α ≠ β ∨ α = 0)) :
    AffineCover B b K (fun α β => α ≠ β ∨ α = 0 ∨ 2 * h * B.card ≤ 2 * e + h) := by
  obtain ⟨u, v, hu, hcov⟩ := hc
  refine ⟨u, v, hu, fun r hr => ?_⟩
  obtain ⟨α, hα, β, hβ, hg, hw⟩ := hcov r hr
  exact ⟨α, hα, β, hβ, hg.imp_right Or.inl, hw⟩

private theorem of_all {e K h : ℕ} {B : Finset (ZMod e)} {b : ZMod e}
    (hsmall : 2 * h * B.card ≤ 2 * e + h)
    (hc : AffineCover B b K (fun _ _ => True)) :
    AffineCover B b K (fun α β => α ≠ β ∨ α = 0 ∨ 2 * h * B.card ≤ 2 * e + h) := by
  simpa only [hsmall, or_true] using hc

set_option maxHeartbeats 1000000

theorem cover_case_00 : CoveredFrom ({0, 1, 9} : Finset (ZMod 16)) 8 6 := by
  intro h hq hrank
  refine ⟨2, by omega, of_distinct ?_⟩
  exact ⟨2, 0, by decide, by decide +kernel⟩

theorem cover_case_01 : CoveredFrom ({0, 1, 15} : Finset (ZMod 16)) 8 6 := by
  intro h hq hrank
  have hcard : ({0, 1, 15} : Finset (ZMod 16)).card = 3 := by decide +kernel
  by_cases hsmall : 2 * h * 3 ≤ 2 * 16 + h
  · refine ⟨2, by omega, of_all (by rw [hcard]; omega) ?_⟩
    exact ⟨1, 3, by decide, by decide +kernel⟩
  · refine ⟨3, by omega, of_distinct ?_⟩
    exact ⟨1, 3, by decide, by decide +kernel⟩

theorem cover_case_02 : CoveredFrom ({0, 1, 2, 17} : Finset (ZMod 18)) 12 5 := by
  intro h hq hrank
  have hcard : ({0, 1, 2, 17} : Finset (ZMod 18)).card = 4 := by decide +kernel
  rw [hcard] at hrank
  refine ⟨1, by omega, of_all (by rw [hcard]; omega) ?_⟩
  exact ⟨1, 2, by decide, by decide +kernel⟩

theorem cover_case_03 : CoveredFrom ({0, 1, 7, 13} : Finset (ZMod 18)) 6 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨3, 0, by decide, by decide +kernel⟩

theorem cover_case_04 : CoveredFrom ({0, 1, 7, 13} : Finset (ZMod 18)) 12 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨3, 0, by decide, by decide +kernel⟩

theorem cover_case_05 : CoveredFrom ({0, 1, 16, 17} : Finset (ZMod 18)) 6 5 := by
  intro h hq hrank
  have hcard : ({0, 1, 16, 17} : Finset (ZMod 18)).card = 4 := by decide +kernel
  rw [hcard] at hrank
  refine ⟨1, by omega, of_all (by rw [hcard]; omega) ?_⟩
  exact ⟨1, 5, by decide, by decide +kernel⟩

theorem cover_case_06 : CoveredFrom ({0, 4, 7, 11} : Finset (ZMod 18)) 6 5 := by
  intro h hq hrank
  have hcard : ({0, 4, 7, 11} : Finset (ZMod 18)).card = 4 := by decide +kernel
  rw [hcard] at hrank
  refine ⟨1, by omega, of_all (by rw [hcard]; omega) ?_⟩
  exact ⟨5, 2, by decide, by decide +kernel⟩

theorem cover_case_07 : CoveredFrom ({0, 5, 8, 13} : Finset (ZMod 18)) 12 5 := by
  intro h hq hrank
  have hcard : ({0, 5, 8, 13} : Finset (ZMod 18)).card = 4 := by decide +kernel
  rw [hcard] at hrank
  refine ⟨1, by omega, of_all (by rw [hcard]; omega) ?_⟩
  exact ⟨7, 2, by decide, by decide +kernel⟩

theorem cover_case_08 : CoveredFrom ({0, 5, 10, 13} : Finset (ZMod 18)) 6 5 := by
  intro h hq hrank
  have hcard : ({0, 5, 10, 13} : Finset (ZMod 18)).card = 4 := by decide +kernel
  rw [hcard] at hrank
  refine ⟨1, by omega, of_all (by rw [hcard]; omega) ?_⟩
  exact ⟨7, 5, by decide, by decide +kernel⟩

theorem cover_case_09 : CoveredFrom ({0, 5, 11, 17} : Finset (ZMod 18)) 6 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨3, 6, by decide, by decide +kernel⟩

theorem cover_case_10 : CoveredFrom ({0, 5, 11, 17} : Finset (ZMod 18)) 12 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨3, 6, by decide, by decide +kernel⟩

theorem cover_case_11 : CoveredFrom ({0, 7, 11, 14} : Finset (ZMod 18)) 12 5 := by
  intro h hq hrank
  have hcard : ({0, 7, 11, 14} : Finset (ZMod 18)).card = 4 := by decide +kernel
  rw [hcard] at hrank
  refine ⟨1, by omega, of_all (by rw [hcard]; omega) ?_⟩
  exact ⟨5, 5, by decide, by decide +kernel⟩

theorem cover_case_12 : CoveredFrom ({0, 1, 13} : Finset (ZMod 24)) 12 9 := by
  intro h hq hrank
  refine ⟨4, by omega, of_distinct ?_⟩
  exact ⟨2, 0, by decide, by decide +kernel⟩

theorem cover_case_13 : CoveredFrom ({0, 1, 23} : Finset (ZMod 24)) 12 9 := by
  intro h hq hrank
  have hcard : ({0, 1, 23} : Finset (ZMod 24)).card = 3 := by decide +kernel
  by_cases hsmall : 2 * h * 3 ≤ 2 * 24 + h
  · refine ⟨4, by omega, of_all (by rw [hcard]; omega) ?_⟩
    exact ⟨1, 5, by decide, by decide +kernel⟩
  · refine ⟨5, by omega, of_distinct ?_⟩
    exact ⟨1, 5, by decide, by decide +kernel⟩

theorem cover_case_14 : CoveredFrom ({0, 5, 17} : Finset (ZMod 24)) 12 9 := by
  intro h hq hrank
  refine ⟨4, by omega, of_distinct ?_⟩
  exact ⟨10, 0, by decide, by decide +kernel⟩

theorem cover_case_15 : CoveredFrom ({0, 5, 19} : Finset (ZMod 24)) 12 9 := by
  intro h hq hrank
  have hcard : ({0, 5, 19} : Finset (ZMod 24)).card = 3 := by decide +kernel
  by_cases hsmall : 2 * h * 3 ≤ 2 * 24 + h
  · refine ⟨4, by omega, of_all (by rw [hcard]; omega) ?_⟩
    exact ⟨5, 5, by decide, by decide +kernel⟩
  · refine ⟨5, by omega, of_distinct ?_⟩
    exact ⟨5, 5, by decide, by decide +kernel⟩

theorem cover_case_16 : CoveredFrom ({0, 7, 17} : Finset (ZMod 24)) 12 9 := by
  intro h hq hrank
  have hcard : ({0, 7, 17} : Finset (ZMod 24)).card = 3 := by decide +kernel
  by_cases hsmall : 2 * h * 3 ≤ 2 * 24 + h
  · refine ⟨4, by omega, of_all (by rw [hcard]; omega) ?_⟩
    exact ⟨7, 5, by decide, by decide +kernel⟩
  · refine ⟨5, by omega, of_distinct ?_⟩
    exact ⟨7, 5, by decide, by decide +kernel⟩

theorem cover_case_17 : CoveredFrom ({0, 7, 19} : Finset (ZMod 24)) 12 9 := by
  intro h hq hrank
  refine ⟨4, by omega, of_distinct ?_⟩
  exact ⟨10, 10, by decide, by decide +kernel⟩

theorem cover_case_18 : CoveredFrom ({0, 11, 13} : Finset (ZMod 24)) 12 9 := by
  intro h hq hrank
  have hcard : ({0, 11, 13} : Finset (ZMod 24)).card = 3 := by decide +kernel
  by_cases hsmall : 2 * h * 3 ≤ 2 * 24 + h
  · refine ⟨4, by omega, of_all (by rw [hcard]; omega) ?_⟩
    exact ⟨11, 5, by decide, by decide +kernel⟩
  · refine ⟨5, by omega, of_distinct ?_⟩
    exact ⟨11, 5, by decide, by decide +kernel⟩

theorem cover_case_19 : CoveredFrom ({0, 11, 23} : Finset (ZMod 24)) 12 9 := by
  intro h hq hrank
  refine ⟨4, by omega, of_distinct ?_⟩
  exact ⟨2, 10, by decide, by decide +kernel⟩

theorem cover_case_20 : CoveredFrom ({0, 1, 2} : Finset (ZMod 27)) 21 10 := by
  intro h hq hrank
  refine ⟨5, by omega, of_distinct ?_⟩
  exact ⟨1, 5, by decide, by decide +kernel⟩

theorem cover_case_21 : CoveredFrom ({0, 1, 2} : Finset (ZMod 27)) 24 10 := by
  intro h hq hrank
  refine ⟨5, by omega, of_distinct ?_⟩
  exact ⟨1, 2, by decide, by decide +kernel⟩

theorem cover_case_22 : CoveredFrom ({0, 1, 14} : Finset (ZMod 27)) 12 10 := by
  intro h hq hrank
  refine ⟨5, by omega, of_distinct ?_⟩
  exact ⟨2, 2, by decide, by decide +kernel⟩

theorem cover_case_23 : CoveredFrom ({0, 1, 14} : Finset (ZMod 27)) 24 10 := by
  intro h hq hrank
  refine ⟨5, by omega, of_distinct ?_⟩
  exact ⟨2, 5, by decide, by decide +kernel⟩

theorem cover_case_24 : CoveredFrom ({0, 1, 26} : Finset (ZMod 27)) 12 10 := by
  intro h hq hrank
  refine ⟨5, by omega, of_distinct ?_⟩
  exact ⟨1, 8, by decide, by decide +kernel⟩

theorem cover_case_25 : CoveredFrom ({0, 1, 26} : Finset (ZMod 27)) 15 10 := by
  intro h hq hrank
  refine ⟨5, by omega, of_distinct ?_⟩
  exact ⟨1, 5, by decide, by decide +kernel⟩

theorem cover_case_26 : CoveredFrom ({0, 1, 2, 3} : Finset (ZMod 27)) 24 7 := by
  intro h hq hrank
  refine ⟨3, by omega, of_distinct ?_⟩
  exact ⟨1, 2, by decide, by decide +kernel⟩

theorem cover_case_27 : CoveredFrom ({0, 1, 2, 26} : Finset (ZMod 27)) 15 7 := by
  intro h hq hrank
  refine ⟨3, by omega, of_distinct ?_⟩
  exact ⟨1, 7, by decide, by decide +kernel⟩

theorem cover_case_28 : CoveredFrom ({0, 1, 2, 26} : Finset (ZMod 27)) 18 7 := by
  intro h hq hrank
  refine ⟨3, by omega, of_distinct ?_⟩
  exact ⟨1, 4, by decide, by decide +kernel⟩

theorem cover_case_29 : CoveredFrom ({0, 1, 10, 19} : Finset (ZMod 27)) 9 7 := by
  intro h hq hrank
  refine ⟨3, by omega, of_distinct ?_⟩
  exact ⟨3, 0, by decide, by decide +kernel⟩

theorem cover_case_30 : CoveredFrom ({0, 1, 10, 19} : Finset (ZMod 27)) 18 7 := by
  intro h hq hrank
  refine ⟨3, by omega, of_distinct ?_⟩
  exact ⟨3, 0, by decide, by decide +kernel⟩

theorem cover_case_31 : CoveredFrom ({0, 1, 13, 14} : Finset (ZMod 27)) 9 7 := by
  intro h hq hrank
  refine ⟨3, by omega, of_distinct ?_⟩
  exact ⟨2, 4, by decide, by decide +kernel⟩

theorem cover_case_32 : CoveredFrom ({0, 1, 13, 14} : Finset (ZMod 27)) 21 7 := by
  intro h hq hrank
  refine ⟨3, by omega, of_distinct ?_⟩
  exact ⟨2, 7, by decide, by decide +kernel⟩

theorem cover_case_33 : CoveredFrom ({0, 1, 14, 15} : Finset (ZMod 27)) 12 7 := by
  intro h hq hrank
  refine ⟨3, by omega, of_distinct ?_⟩
  exact ⟨2, 2, by decide, by decide +kernel⟩

theorem cover_case_34 : CoveredFrom ({0, 1, 25, 26} : Finset (ZMod 27)) 9 7 := by
  intro h hq hrank
  refine ⟨3, by omega, of_distinct ?_⟩
  exact ⟨1, 8, by decide, by decide +kernel⟩

theorem cover_case_35 : CoveredFrom ({0, 1, 25, 26} : Finset (ZMod 27)) 12 7 := by
  intro h hq hrank
  refine ⟨3, by omega, of_distinct ?_⟩
  exact ⟨1, 5, by decide, by decide +kernel⟩

theorem cover_case_36 : CoveredFrom ({0, 1, 2, 3, 4, 26} : Finset (ZMod 27)) 21 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨1, 3, by decide, by decide +kernel⟩

theorem cover_case_37 : CoveredFrom ({0, 1, 2, 13, 14, 15} : Finset (ZMod 27)) 24 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨2, 3, by decide, by decide +kernel⟩

theorem cover_case_38 : CoveredFrom ({0, 1, 7, 14, 20, 21} : Finset (ZMod 27)) 12 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨4, 3, by decide, by decide +kernel⟩

theorem cover_case_39 : CoveredFrom ({0, 1, 23, 24, 25, 26} : Finset (ZMod 27)) 6 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨1, 9, by decide, by decide +kernel⟩

theorem cover_case_40 : CoveredFrom ({0, 1, 2, 3, 4, 5, 26} : Finset (ZMod 27)) 21 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨1, 3, by decide, by decide +kernel⟩

theorem cover_case_41 : CoveredFrom ({0, 1, 2, 3, 4, 25, 26} : Finset (ZMod 27)) 18 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨1, 3, by decide, by decide +kernel⟩

theorem cover_case_42 : CoveredFrom ({0, 1, 2, 10, 11, 19, 20} : Finset (ZMod 27)) 9 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨3, 0, by decide, by decide +kernel⟩

theorem cover_case_43 : CoveredFrom ({0, 1, 2, 10, 11, 19, 20} : Finset (ZMod 27)) 18 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨3, 0, by decide, by decide +kernel⟩

theorem cover_case_44 : CoveredFrom ({0, 1, 2, 13, 14, 15, 16} : Finset (ZMod 27)) 24 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨2, 3, by decide, by decide +kernel⟩

theorem cover_case_45 : CoveredFrom ({0, 1, 2, 13, 14, 15, 26} : Finset (ZMod 27)) 9 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨2, 3, by decide, by decide +kernel⟩

theorem cover_case_46 : CoveredFrom ({0, 1, 2, 23, 24, 25, 26} : Finset (ZMod 27)) 9 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨1, 6, by decide, by decide +kernel⟩

theorem cover_case_47 : CoveredFrom ({0, 1, 5, 10, 14, 19, 23} : Finset (ZMod 27)) 9 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨6, 0, by decide, by decide +kernel⟩

theorem cover_case_48 : CoveredFrom ({0, 1, 5, 10, 14, 19, 23} : Finset (ZMod 27)) 18 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨6, 0, by decide, by decide +kernel⟩

theorem cover_case_49 : CoveredFrom ({0, 1, 6, 11, 16, 17, 22} : Finset (ZMod 27)) 15 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨5, 3, by decide, by decide +kernel⟩

theorem cover_case_50 : CoveredFrom ({0, 1, 7, 8, 14, 20, 21} : Finset (ZMod 27)) 12 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨4, 3, by decide, by decide +kernel⟩

theorem cover_case_51 : CoveredFrom ({0, 1, 7, 13, 14, 20, 21} : Finset (ZMod 27)) 18 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨4, 3, by decide, by decide +kernel⟩

theorem cover_case_52 : CoveredFrom ({0, 1, 12, 13, 14, 25, 26} : Finset (ZMod 27)) 18 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨2, 6, by decide, by decide +kernel⟩

theorem cover_case_53 : CoveredFrom ({0, 1, 22, 23, 24, 25, 26} : Finset (ZMod 27)) 6 4 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨1, 6, by decide, by decide +kernel⟩

theorem cover_case_54 : CoveredFrom ({0, 1, 2} : Finset (ZMod 32)) 28 12 := by
  intro h hq hrank
  refine ⟨7, by omega, of_distinct ?_⟩
  exact ⟨1, 3, by decide, by decide +kernel⟩

theorem cover_case_55 : CoveredFrom ({0, 1, 16} : Finset (ZMod 32)) 28 12 := by
  intro h hq hrank
  refine ⟨7, by omega, of_distinct ?_⟩
  exact ⟨2, 6, by decide, by decide +kernel⟩

theorem cover_case_56 : CoveredFrom ({0, 1, 17} : Finset (ZMod 32)) 16 12 := by
  intro h hq hrank
  refine ⟨7, by omega, of_distinct ?_⟩
  exact ⟨2, 0, by decide, by decide +kernel⟩

theorem cover_case_57 : CoveredFrom ({0, 1, 31} : Finset (ZMod 32)) 16 12 := by
  intro h hq hrank
  refine ⟨7, by omega, of_distinct ?_⟩
  exact ⟨1, 7, by decide, by decide +kernel⟩

theorem cover_case_58 : CoveredFrom ({0, 1, 2, 3} : Finset (ZMod 32)) 28 9 := by
  intro h hq hrank
  refine ⟨4, by omega, of_distinct ?_⟩
  exact ⟨1, 3, by decide, by decide +kernel⟩

theorem cover_case_59 : CoveredFrom ({0, 1, 2, 31} : Finset (ZMod 32)) 20 9 := by
  intro h hq hrank
  refine ⟨4, by omega, of_distinct ?_⟩
  exact ⟨1, 6, by decide, by decide +kernel⟩

theorem cover_case_60 : CoveredFrom ({0, 1, 11, 22} : Finset (ZMod 32)) 20 9 := by
  intro h hq hrank
  refine ⟨4, by omega, of_distinct ?_⟩
  exact ⟨3, 3, by decide, by decide +kernel⟩

theorem cover_case_61 : CoveredFrom ({0, 1, 30, 31} : Finset (ZMod 32)) 12 9 := by
  intro h hq hrank
  refine ⟨4, by omega, of_distinct ?_⟩
  exact ⟨1, 8, by decide, by decide +kernel⟩

theorem cover_case_62 : CoveredFrom ({0, 1, 2, 3, 17, 18, 19} : Finset (ZMod 32)) 16 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨2, 0, by decide, by decide +kernel⟩

theorem cover_case_63 : CoveredFrom ({0, 1, 2, 3, 29, 30, 31} : Finset (ZMod 32)) 16 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨1, 7, by decide, by decide +kernel⟩

theorem cover_case_64 : CoveredFrom ({0, 1, 6, 11, 17, 22, 27} : Finset (ZMod 32)) 16 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨6, 0, by decide, by decide +kernel⟩

theorem cover_case_65 : CoveredFrom ({0, 1, 10, 11, 21, 22, 31} : Finset (ZMod 32)) 16 5 := by
  intro h hq hrank
  refine ⟨1, by omega, of_distinct ?_⟩
  exact ⟨3, 7, by decide, by decide +kernel⟩

end Erdos361.Row0
