module

public import Erdos361.UpperBound.Shared.Window

import Erdos361.UpperBound.Anchors.A16.Labels
import Erdos361.UpperBound.Shared.Receiver

/-! # Packing a physical prefix in the occupied quotient labels -/

@[expose] public section

namespace Erdos361.A15

open Shared

/-- The occupied quotient labels bound the count in the whole physical prefix. -/
theorem growth_prefix_count {S : AddSubmonoid ℕ} {x T e : ℕ}
    (he : e ∣ x) (hx : x = leastPositive S) (hTx : x ≤ T) :
    let B := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
    (e : ℝ) * semigroupPrefixCard S T ≤ (B.card : ℝ) * ((T : ℝ) - x + e) := by
  let B := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
  have hcover : ∀ z : ℕ, 1 ≤ z → z ≤ T → z ∈ S → (z : ZMod e) ∈ B := by
    intro z _ hzT hzS
    exact Finset.mem_image.mpr ⟨(z : ZMod x), natCast_mem_rowResidues hzS hzT,
      ZMod.cast_natCast he z⟩
  have hsum := A16.prefixCard_eq_sum_labels B hcover
  have hpack (r : ZMod e) : (e : ℝ) * (labelMembers S T e r).card ≤ (T : ℝ) - x + e := by
    have h := mul_card_le_of_modEq (F := labelMembers S T e r) (A := (x : ℤ)) (B := (T : ℤ))
      (fun z hz => by
        have h := mem_labelMembers.mp hz
        have hz₀ : 0 < z := h.1.1
        have hzx : x ≤ z := hx ▸ Nat.sInf_le ⟨hz₀, h.2.1⟩
        exact ⟨by exact_mod_cast hzx, by exact_mod_cast h.1.2⟩)
      (fun z hz w hw => (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hw).2.2.symm))
    rw [max_eq_right (by omega)] at h
    exact_mod_cast h
  rw [hsum, Nat.cast_sum, Finset.mul_sum]
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := B) fun r _ => hpack r

end Erdos361.A15
