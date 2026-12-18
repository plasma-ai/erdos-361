module

public import Erdos361.Exact.BandHighMiddleChain

/-!
# The upper edge of the complementary plateau

Start at two sites below the largest prefix term t. After adding t
once, any surviving sites lie above t, so the middle chain applies.
The residue modulo t recovers the smaller of the two initial offsets.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The first two additions use t as the larger summand. -/
private theorem outer_plateau_top_chain {m n t y z : ℕ} {A : Finset ℕ}
    (hm : 7 ≤ m) (heven : n = 2 * (n / 2)) (hsum : n + 2 * t = y + z + m * t)
    (hy₀ : 0 < y) (hyz : y < z) (hzt : z < t)
    (ha : Avoids A n) (ht : t ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    ∃ x : ℕ, y + t ≤ x ∧ x < n / 2 ∧ x ∉ A ∧ n - x ∉ A ∧
      (x % t = y ∨ x % t = z) := by
  have hmt := Nat.mul_le_mul_right t hm
  have hleft : n - (y + t) ∉ A := band_high_three ha hy ht (by omega) (by omega) (by omega)
  have hright : n - (z + t) ∉ A := band_high_three ha hz ht hzt (by omega) (by omega)
  have hmy : (y + t) % t = y := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hmz : (z + t) % t = z := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hzt]
  by_cases hy' : y + t ∈ A
  · by_cases hz' : z + t ∈ A
    · have hsum' : y + t + (z + t) + (m - 4) * t = n := by
        rw [Nat.sub_mul]
        omega
      obtain ⟨x, hlo, hhi, hx, hx', hmod⟩ := band_high_middle_chain ha heven ht hy' hz'
        (by omega) (by omega) (by omega) hsum'
      rw [hmy, hmz] at hmod
      exact ⟨x, by omega, hhi, hx, hx', hmod⟩
    · exact ⟨z + t, by omega, by omega, hz', hright, Or.inr hmz⟩
  · exact ⟨y + t, le_rfl, by omega, hy', hleft, Or.inl hmy⟩

/-- The upper deviation b forces twice as many missing prefix sites
or empty complementary pairs in the prescribed residue region. -/
theorem outer_plateau_high_top {m n N t b W : ℕ} {A : Finset ℕ}
    (hm : 7 ≤ m) (hn : n + m * b = m * t) (heven : n = 2 * (n / 2))
    (hnear : W + m * b < t) (hr : N + m * b ≤ 2 * t) (ha : Avoids A n) (ht : t ∈ A)
    (p : ℕ → Prop) [DecidablePred p] (hp : ∀ y, N < y → y ≤ n / 2 → t ≤ y % t + m * b → p y) :
    2 * b ≤ (Ioc W t \ A).card +
      ((Ioc N (n / 2)).filter fun y => p y ∧ y ∉ A ∧ n - y ∉ A).card := by
  let H := (Ioc N (n / 2)).filter fun y => p y ∧ y ∉ A ∧ n - y ∉ A
  let f (x : ℕ) := min (t - x % t) (x % t + m * b - t)
  have hsub : Icc 1 (2 * b) ⊆ ((Ioc W t \ A) ∪ H).image f := by
    intro i hi
    obtain ⟨hi, hib⟩ := mem_Icc.mp hi
    have hmb := Nat.mul_le_mul_right b hm
    let y := t - (m * b - i)
    let z := t - i
    have hy : W < y := by dsimp [y]; omega
    have hyz : y < z := by dsimp [y, z]; omega
    have hzt : z < t := by dsimp [z]; omega
    have hres (x : ℕ) (hx : x % t = y ∨ x % t = z) : f x = i := by
      dsimp [y, z] at hx
      unfold f
      omega
    apply mem_image.mpr
    by_cases hyA : y ∈ A
    · by_cases hzA : z ∈ A
      · have hsum : n + 2 * t = y + z + m * t := by dsimp [y, z]; omega
        obtain ⟨x, hlo, hhi, hx, hx', hmod⟩ := outer_plateau_top_chain hm heven hsum
          (by omega) hyz hzt ha ht hyA hzA
        have hlow : N < x := by dsimp [y] at hlo; omega
        have hmod' : t ≤ x % t + m * b := by dsimp [y, z] at hmod; omega
        exact ⟨x, mem_union_right _ (mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨hlow, hhi.le⟩, hp x hlow hhi.le hmod', hx, hx'⟩), hres x hmod⟩
      · exact ⟨z, mem_union_left _ (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega, hzt.le⟩, hzA⟩),
          hres z (Or.inr (Nat.mod_eq_of_lt hzt))⟩
    · exact ⟨y, mem_union_left _ (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hy, by omega⟩, hyA⟩),
        hres y (Or.inl (Nat.mod_eq_of_lt (hyz.trans hzt)))⟩
  have hcount := ((card_le_card hsub).trans card_image_le).trans (card_union_le (Ioc W t \ A) H)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcount

end Erdos361.Reciprocal
