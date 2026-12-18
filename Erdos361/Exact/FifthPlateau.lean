module

public import Erdos361.Exact.FifthPlateauGap
import Erdos361.Exact.BandCount
import Erdos361.Exact.BandCountTop

/-! # The order-six plateau on the fifth band -/

@[expose] public section

namespace Erdos361.Reciprocal

set_option maxRecDepth 4096 in
/-- A dense interval of order six bounds the lower count throughout
the fifth band. The gap lets us truncate just above n / 6. -/
theorem fifth_plateau_upper {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (_hl : n / 6 ≤ N) (hu : 5 * N ≤ n) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hholes : 100000000 * ((Finset.Ioc (n / 7) (n / 6) \ A).card + 1) ≤ n) :
    A.card ≤ n / 42 + 7 := by
  let u := n / 7
  let V := n / 6
  let H := (Finset.Ioc u V \ A).card
  let B := 6 * (6 * (H + 6) + 2)
  let M := V + B
  have hsmall : 100000000 * (H + 1) ≤ n := hholes
  have hgap := fifth_plateau_gap (H := H) (B := B) (W := N + 1) hd ha rfl rfl
    (by unfold B; omega)
  have hAM : A ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hA hx)
    exact Finset.mem_Icc.mpr ⟨hx1, le_of_not_gt (fun h =>
      hgap x (Finset.mem_Ico.mpr ⟨h.le, Nat.lt_succ_of_le hxN⟩) hx)⟩
  let L := (Finset.Ioc u M \ A).card
  have hL : L ≤ H + B := by
    have hsub : Finset.Ioc u M \ A ⊆ (Finset.Ioc u V \ A) ∪ Finset.Ioc V M := by
      intro x hx
      obtain ⟨hxI, hnot⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxl, hxu⟩ := Finset.mem_Ioc.mp hxI
      rcases le_or_gt x V with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨hxl, h⟩, hnot⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨h, hxu⟩)
    have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ioc] at hcount
    simpa [L, H, M] using hcount
  have hnu : n = (6 + 1) * u := by unfold u; omega
  have hkb : n + 6 * B = 6 * M := by unfold M V; omega
  have htotal : A.card + B ≤ M - (u - (6 + 1) / 2) + (6 - 2) := by
    apply band_upper_of_top (H := L) (z := 0) (by decide : 2 ≤ 6) hnu (by omega) (by omega)
      hAM ha rfl rfl (by unfold B at *; omega)
    intro E hEA hE v hBv T hTA hT h hh htop
    rw [zero_add] at hE hBv htop
    exact band_plateau_top_card_le (by decide : 2 ≤ 6) hkb ha hEA hE hBv hTA hT hh htop
  unfold M V u at htotal
  omega

end Erdos361.Reciprocal
