module

public import Erdos361.UpperBound.Outer.Bands.TopReserve
public import Erdos361.UpperBound.Outer.Sparse
import Mathlib.Tactic.Ring

/-! # Physical packing over a sparse missing divisor -/

@[expose] public section

namespace Erdos361

/-- In a sparse phase at a missing divisor `e`, each physical label has occupied
length at most half the cutoff. There is no terminal rounding error: every positive
member is in one of the `E / x` blocks with positive quotient by the least element. -/
theorem two_mul_labelMembers_le_of_sparsePhases {S : AddSubmonoid ℕ} {n x E e J : ℕ}
    (hx : 0 < x) (hxmin : ∀ z ∈ S, 0 < z → x ≤ z) (he : 0 < e) (hex : e ∣ x)
    (hen : ¬ e ∣ n) (heJ : e < J) (hsp : SparsePhases S n x E J) (r : ZMod e) :
    2 * (labelMembers S E e r).card * e ≤ E := by
  classical
  have : NeZero x := ⟨hx.ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  let ψ := (ZMod.castHom hex (ZMod e)).toAddMonoidHom
  let H := ψ.ker
  have hindex : H.index = e := by
    change ψ.ker.index = e
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective ψ
      (ZMod.castHom_surjective hex), AddSubgroup.card_top, Nat.card_zmod]
  have hnH : (n : ZMod x) ∉ H := by
    rw [natCast_mem_iff_index_dvd, hindex]
    exact hen
  obtain ⟨g, hg⟩ : ∃ g, ψ g = r := ZMod.castHom_surjective hex r
  let D := (rowResidues S x E).filter fun u => u - g ∈ H
  have hD : 2 * D.card ≤ Nat.card H := by
    convert hsp H hnH (hindex ▸ heJ) g using 1
    congr 2
    ext u
    simp [D]
  have hc : Nat.card H * e = x := by rw [← hindex, AddSubgroup.card_mul_index, Nat.card_zmod]
  let T := (Finset.Icc 1 (E / x)) ×ˢ D
  have hcount : (labelMembers S E e r).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun z : ℕ => (z / x, (z : ZMod x)))
    · intro z hz
      obtain ⟨hz0, hzE, hzS, hzr⟩ := mem_labelMembers.mp hz
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (hxmin z hzS (by omega)) hx, Nat.div_le_div_right hzE⟩,
        Finset.mem_filter.mpr ⟨natCast_mem_rowResidues hzS hzE, ?_⟩⟩
      change ψ ((z : ZMod x) - g) = 0
      rw [map_sub, hg, sub_eq_zero]
      change (ZMod.castHom hex (ZMod e)) (z : ZMod x) = r
      simpa only [map_natCast] using hzr
    · intro u _ v _ huv
      have hq := congrArg Prod.fst huv
      have hr := congrArg Prod.snd huv
      change u / x = v / x at hq
      have hm := (ZMod.natCast_eq_natCast_iff' u v x).mp hr
      change u % x = v % x at hm
      have h := Nat.mod_add_div u x
      rw [hm, hq, Nat.mod_add_div] at h
      exact h.symm
  have hcnt : (labelMembers S E e r).card ≤ (E / x) * D.card := by
    simpa [T, Finset.card_product, Nat.card_Icc] using hcount
  calc 2 * (labelMembers S E e r).card * e ≤ 2 * ((E / x) * D.card) * e :=
         Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcnt)
       _ = (E / x) * (2 * D.card * e) := by ring
       _ ≤ (E / x) * x := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right e hD).trans_eq hc)
       _ ≤ E := Nat.div_mul_le_self _ _

end Erdos361
