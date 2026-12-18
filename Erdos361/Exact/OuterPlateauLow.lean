module

public import Erdos361.Exact.BandCount
import Erdos361.Exact.BandCountTop

/-!
# The lower cutoff on an outer plateau

A competitive prefix fits below V + D even when its original cutoff
is much larger. The extra D sites cost at most D additional holes.
The reflected high interval then removes the entire apparent gain.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- A small margin above the reciprocal is enough to apply the plateau
count with only a bound on the holes in the original dense interval. -/
theorem outer_plateau_low {m n U V D : ℕ} {A : Finset ℕ}
    (hm : 7 ≤ m) (hn : n = (m + 1) * U) (hv : n = m * V)
    (hA : A ⊆ Icc 1 (V + D)) (ha : Avoids A n) (hH : (Ioc U V \ A).card + 1 ≤ D)
    (hD : (2 * (m + 1) ^ 5 + m) * D ≤ V - U) :
    A.card ≤ V - U + (m + 1) / 2 + (m - 2) := by
  let H := (Ioc U (V + D) \ A).card
  have hsub : Ioc U (V + D) \ A ⊆ (Ioc U V \ A) ∪ Ioc V (V + D) := by
    intro x hx
    obtain ⟨hxI, hxA⟩ := mem_sdiff.mp hx
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hxI
    rcases le_or_gt x V with h | h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hl, h⟩, hxA⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨h, hu⟩)
  have hholes : H + 1 ≤ 2 * D := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Ioc] at h
    unfold H
    omega
  have hwidth : U ≤ V := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    rw [← hv, hn, Nat.succ_mul]
    omega
  have hbudget := band_budget m H
  have hcost := Nat.mul_le_mul_left ((m + 1) ^ 5) hholes
  rw [Nat.mul_left_comm] at hcost
  rw [Nat.add_mul, Nat.mul_assoc] at hD
  have htarget : n + m * D = m * (V + D) := by rw [hv, Nat.mul_add]
  have htotal : A.card + D ≤ V + D - (U - (m + 1) / 2) + (m - 2) := by
    apply band_upper_of_top (H := H) (z := 0) (by omega : 2 ≤ m) hn (by omega)
      (by omega) hA ha rfl rfl (by omega)
    intro E hEA hE v hBv T hTA hT h hh htop
    rw [zero_add] at hE hBv htop
    exact band_plateau_top_card_le (by omega) htarget ha hEA hE hBv hTA hT hh htop
  omega

end Erdos361.Reciprocal
