module

public import Erdos361.Exact.TenSideSmallSpecialCensus
import Erdos361.Exact.TenSideSmallSpecialReflected
import Erdos361.Certificates.Row26Doubled.SpecialNineteen
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! # Special doubled orders on the order-thirteen ramp -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open A15 Certificates.Row26Doubled

/-- At nine the nonzero target is three or six. At the prime orders
a unit carries the target to one and preserves the tail heights.
The census covers all supports, regardless of their proper-order ranks. -/
theorem ten_side_small_special {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} (D : TenSideSmallData U S P a s)
    (ha : 133 / 5720 ≤ a) (hs : s ≤ 7 / 23) (he : e ∈ ([9, 13, 17, 19] : List ℕ))
    (L : Finset (ZMod e)) (b : ZMod e) (hL₀ : 0 ∈ L) (hL : 2 * L.card + 1 = e)
    (hmiss : b ∉ L + L) (_hcontracted : ContractedTailRanks L b)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ L, ProfileTail U S (1 : ZMod e) r (1 / 2 - a)) : False := by
  classical
  have hrefl := ten_side_small_reflected he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hL₀, 0, hL₀, by simp [hz]⟩)
  have htarget : ∃ u q : ℕ, IsUnit (u : ZMod e) ∧ (u : ZMod e) * b = (q : ZMod e) ∧
      checkSpecialWith e q (specialLeaf specialWords specialReflected e q) = true := by
    rcases he with rfl | he
    · obtain ⟨n, hcn, hbn⟩ := (D.hD.and hb).exists
      have hn₃ := Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 4620).trans hcn)
      have hres := congrArg ZMod.val hbn
      rw [ZMod.val_natCast] at hres
      have hbmod : b.val % 3 = 0 := by
        rw [← hres, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), hn₃]
      have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb₀ ((ZMod.val_eq_zero b).mp h)
      have hblt := b.val_lt
      refine ⟨1, b.val, by simp, by simp, ?_⟩
      rcases (show b.val = 3 ∨ b.val = 6 by omega) with h | h
      · rw [h]; exact special_ok_9_3
      · rw [h]; exact special_ok_9_6
    · have hp : Nat.Prime e := by rcases he with rfl | rfl | rfl <;> decide
      let : Fact (Nat.Prime e) := ⟨hp⟩
      have hbunit : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
      refine ⟨(b⁻¹).val, 1, ?_, ?_, ?_⟩
      · rw [ZMod.natCast_zmod_val]
        exact hbunit.inv
      · rw [ZMod.natCast_zmod_val, ZMod.inv_mul_of_unit _ hbunit, Nat.cast_one]
      · rcases he with rfl | rfl | rfl
        · exact special_ok_13_1
        · exact special_ok_17_1
        · exact special_ok_19_1
  obtain ⟨u, q, hu, hub, hcheck⟩ := htarget
  let T := L.image (fun r => (u : ZMod e) * r)
  have hT₀ : 0 ∈ T := Finset.mem_image.mpr ⟨0, hL₀, mul_zero _⟩
  have hT : 2 * T.card + 1 = e := by
    rw [show T.card = L.card from
      Finset.card_image_of_injective _ (fun _ _ h => hu.mul_left_cancel h), hL]
  have hmiss' : (q : ZMod e) ∉ T + T := by
    intro ht
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    apply hmiss
    refine Finset.mem_add.mpr ⟨r, hr, v, hv, hu.mul_left_cancel ?_⟩
    rw [mul_add, hub, hxy]
  have htail' (r : ZMod e) (hr : r ∈ T) : ProfileTail U S (u : ZMod e) r (1 / 2 - a) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    intro ε hε
    filter_upwards [htail t ht ε hε] with n hn z hz hheight
    exact hn z (by simpa only [one_mul] using hu.mul_left_cancel hz) hheight
  have hb' : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (q : ZMod e) :=
    hb.mono fun _ hn => by rw [hn, hub]
  have : NeZero e := ⟨by omega⟩
  exact ten_side_small_special_census D ha hs (by omega) (by omega) hu T hT₀ hT hmiss'
    htail' hb' hcheck hrefl

end Erdos361.Reciprocal
