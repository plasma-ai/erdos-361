module

public import Erdos361.Exact.SevenRightSatRows
import Erdos361.Certificates.Row17Saturated.Supports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality at saturated orders seven and nine

At order seven the exceptional class is three. Either the other
two classes pair to a tail complement or one of them pairs with
three. At order nine the exceptional class is six. Two more classes
have a double landing opposite a tail. The remaining class pairs
with one of those two or with six.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

open Certificates.Row17Saturated

private theorem seven_right_sat_seven_cases (C : Finset (ZMod 7))
    (h0 : 0 ∈ C) (hc : C.card = 3) (hmiss : (6 : ZMod 7) ∉ C + C) :
    ∃ x y : ZMod 7, 0 ∉ ({x, y, 3} : Finset (ZMod 7)) ∧ x ∉ ({y, 3} : Finset (ZMod 7)) ∧
      y ≠ 3 ∧ (∀ i ∉ ({0, x, y, 3} : Finset (ZMod 7)), 6 - i ∈ C) ∧
      6 - 2 • x ∈ C ∧
      ((6 - (x + y) ∈ C ∧ 6 - 3 • y ∈ C) ∨
       (3 • x = 6 ∧ 6 - (y + 3) ∈ C ∧
        (6 - 3 • y ∈ C ∨ (6 - 4 • y ∈ C ∧ 6 • y = 6)))) := by
  rcases support_cover_seven C h0 hc hmiss with rfl | rfl | rfl | rfl
  · exact ⟨2, 1, by decide +kernel⟩
  · exact ⟨1, 4, by decide +kernel⟩
  · exact ⟨2, 5, by decide +kernel⟩
  · exact ⟨4, 5, by decide +kernel⟩

/-- At order seven the zero class has no limiting deficit. -/
theorem seven_right_sat_seven {s : ℝ} {m : ZMod 7 → ℝ} {C : Finset (ZMod 7)}
    (h0 : 0 ∈ C) (hc : C.card = 3) (hmiss : (6 : ZMod 7) ∉ C + C)
    (H : SevenRightSatRows s 6 C m) : m 0 = s := by
  obtain ⟨x, y, hz, hx, hy, hout, hx₂, hcases⟩ := seven_right_sat_seven_cases C h0 hc hmiss
  have hsum := H.total
  rw [← Finset.sum_subset (Finset.subset_univ {0, x, y, 3}) (fun i _ hi => H.absent i (hout i hi)),
    Finset.sum_insert hz, Finset.sum_insert hx, Finset.sum_insert (by simpa using hy),
    Finset.sum_singleton] at hsum
  have h₃ := H.double 3 (by decide)
  have hx' := H.copies x 2 (by decide) hx₂
  norm_num only [Nat.cast_ofNat] at hsum hx'
  apply le_antisymm H.zero
  by_contra! hw
  rcases hcases with ⟨hxy, hy₃⟩ | ⟨hx₃, hy3, hy'⟩
  · have hy' := H.copies y 3 (by decide) hy₃
    norm_num only [Nat.cast_ofNat] at hy'
    by_cases hxp : 0 < m x
    · by_cases hyp : 0 < m y
      · linarith only [H.pair x y hxy hxp hyp, h₃.1, hsum]
      · linarith only [hyp, hx', H.lo, h₃.1, hsum]
    · linarith only [hxp, hy', H.lo, h₃.1, hsum]
  · have hcharge := H.charge x 2 3 (by decide) (by decide) hx₂ hx₃
    norm_num only [Nat.cast_ofNat] at hcharge
    by_cases hp : 0 < m 3
    · by_cases hyp : 0 < m y
      · linarith only [H.pair y 3 hy3 hyp hp, h₃.2 hp, H.hi, hsum, hcharge]
      · have h := H.copies 3 2 (by decide) (by rwa [show 2 • (3 : ZMod 7) = 6 by decide,
          sub_self])
        norm_num only [Nat.cast_ofNat] at h
        linarith only [h, hw, hsum, hyp, hcharge]
    · rcases hy' with h | ⟨h, h₆⟩
      · have hcost := H.copies y 3 (by decide) h
        norm_num only [Nat.cast_ofNat] at hcost
        linarith only [hcost, hw, hsum, hp, hcharge]
      · have hcost := H.charge y 4 6 (by decide) (by decide) h h₆
        norm_num only [Nat.cast_ofNat] at hcost
        linarith only [hcost, hw, hsum, hp, hcharge]

private theorem seven_right_sat_nine_cases (C : Finset (ZMod 9))
    (h0 : 0 ∈ C) (hc : C.card = 4) (hmiss : (3 : ZMod 9) ∉ C + C) :
    ∃ x y z : ZMod 9, 0 ∉ ({x, y, z, 6} : Finset (ZMod 9)) ∧
      x ∉ ({y, z, 6} : Finset (ZMod 9)) ∧ y ∉ ({z, 6} : Finset (ZMod 9)) ∧
      z ≠ 6 ∧ (∀ i ∉ ({0, x, y, z, 6} : Finset (ZMod 9)), 3 - i ∈ C) ∧
      3 - 2 • x ∈ C ∧ 3 - 2 • y ∈ C ∧
      ((3 - (y + z) ∈ C ∧ (3 - 2 • z ∈ C ∨ 3 - 4 • z ∈ C)) ∨
       (3 - (z + 6) ∈ C ∧ 3 - 4 • z ∈ C ∧ 6 • z = 3)) := by
  rcases support_cover_nine C h0 hc hmiss with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 4, 5, by decide +kernel⟩
  · exact ⟨1, 4, 7, by decide +kernel⟩
  · exact ⟨1, 8, 5, by decide +kernel⟩
  · exact ⟨1, 7, 8, by decide +kernel⟩
  · exact ⟨4, 5, 2, by decide +kernel⟩
  · exact ⟨4, 7, 2, by decide +kernel⟩
  · exact ⟨2, 5, 8, by decide +kernel⟩
  · exact ⟨7, 2, 8, by decide +kernel⟩

/-- At order nine the limiting mass is strictly too small. -/
theorem seven_right_sat_nine {s : ℝ} {m : ZMod 9 → ℝ} {C : Finset (ZMod 9)}
    (h0 : 0 ∈ C) (hc : C.card = 4) (hmiss : (3 : ZMod 9) ∉ C + C)
    (H : SevenRightSatRows s 3 C m) : False := by
  obtain ⟨x, y, z, h₀, hx, hy, hz, hout, hx₂, hy₂, hcases⟩ :=
    seven_right_sat_nine_cases C h0 hc hmiss
  have hsum := H.total
  rw [← Finset.sum_subset (Finset.subset_univ {0, x, y, z, 6})
    (fun i _ hi => H.absent i (hout i hi)), Finset.sum_insert h₀, Finset.sum_insert hx,
    Finset.sum_insert hy, Finset.sum_insert (by simpa using hz), Finset.sum_singleton] at hsum
  have h₆ := H.double 6 (by decide)
  have hx' := H.copies x 2 (by decide) hx₂
  have hy' := H.copies y 2 (by decide) hy₂
  norm_num only [Nat.cast_ofNat] at hsum hx' hy'
  rcases hcases with ⟨hyz, hz'⟩ | ⟨hz6, hz₄, hz₆⟩
  · by_cases hzp : 0 < m z
    · by_cases hyp : 0 < m y
      · linarith only [H.pair y z hyz hyp hzp, hx', H.hi, h₆.1, hsum]
      · rcases hz' with h | h
        · have hcost := H.copies z 2 (by decide) h
          norm_num only [Nat.cast_ofNat] at hcost
          linarith only [hcost, hx', hyp, H.lo, h₆.1, hsum]
        · have hcost := H.copies z 4 (by decide) h
          norm_num only [Nat.cast_ofNat] at hcost
          linarith only [hcost, hx', hyp, H.lo, h₆.1, hsum]
    · linarith only [hzp, hx', hy', H.lo, h₆.1, hsum]
  · by_cases hp : 0 < m 6
    · by_cases hzp : 0 < m z
      · linarith only [H.pair z 6 hz6 hzp hp, hx', hy', H.hi, h₆.2 hp, hsum]
      · linarith only [hzp, hx', hy', H.lo, h₆.1, hsum]
    · have hcharge := H.charge z 4 6 (by decide) (by decide) hz₄ hz₆
      norm_num only [Nat.cast_ofNat] at hcharge
      linarith only [hcharge, hx', hy', H.hi, H.zero, hsum, hp]

end Erdos361.Reciprocal
