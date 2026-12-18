module

public import Erdos361.UpperBound.Outer.Bands.TopReserveDivisor
public import Erdos361.UpperBound.Outer.Bands.TopReserveFiber
public import Erdos361.UpperBound.Outer.Bands.TopReserveWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Packing the accessible and inaccessible labels separately -/

@[expose] public section

namespace Erdos361

/-- A single accessible occupied label needs a deficit of at least `n/(d+1) - 1`.
A sparse label already pays by the band height, while a dense one pays by its own
doubled reserve. -/
theorem le_topLabelDeficit_of_accessible {S : AddSubmonoid ℕ} {n x d k : ℕ} {s : ℝ}
    (hn : n ∉ S) (hx : 0 < x) (hxS : x ∈ S) (hxmin : ∀ z ∈ S, 0 < z → x ≤ z)
    (hdx : d ∣ x) (hd : 2 * (k + 1) ≤ d) (hs : 1 / ((k : ℝ) + 1) ≤ s) {r : ZMod d}
    (hocc : (labelMembers S ⌊s * n⌋₊ d r).Nonempty) (hacc : ∃ t : ℕ, t • r = (n : ZMod d)) :
    (n : ℝ) / (d + 1) - 1 ≤ topLabelDeficit S ⌊s * n⌋₊ d r := by
  classical
  let E := ⌊s * n⌋₊
  let Y := topLabelDeficit S E d r
  have : NeZero d := ⟨by omega⟩
  by_cases hden : 2 * Y ≤ E
  · obtain ⟨t, ht⟩ := hacc
    have hres : ∃ t' : ℕ, t' • r = (n : ZMod d) - (r + r) := by
      let v : ZMod d := (t : ZMod d) - 2
      refine ⟨v.val, ?_⟩
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, ← ht, nsmul_eq_mul]
      dsimp [v]
      ring
    have hlt := lt_single_word_topLabelReserve_of_notMem (by omega : 0 < d) hdx hx hxS hxmin hn
      hden hocc hres
    change n < (d - 1) * Y + 2 * Y at hlt
    have h₁ : (n : ℝ) < ((d - 1 : ℕ) : ℝ) * Y + 2 * Y := by exact_mod_cast hlt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h₁
    have hh : (n : ℝ) / (d + 1) ≤ Y := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    change (n : ℝ) / (d + 1) - 1 ≤ Y
    linarith
  · have hE : s * n < (E : ℝ) + 1 := Nat.lt_floor_add_one _
    have hY : (E : ℝ) < 2 * Y := by exact_mod_cast lt_of_not_ge hden
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hks : 1 ≤ s * (k + 1) := (div_le_iff₀ hk).mp hs
    have hdiv : (n : ℝ) / (k + 1) ≤ s * n := (div_le_iff₀ hk).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hks (Nat.cast_nonneg n)])
    have hsmall : (n : ℝ) / (d + 1) ≤ (n / (k + 1)) / 2 := by
      rw [div_div]
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      have h : 2 * ((k : ℝ) + 1) ≤ d := by exact_mod_cast hd
      linarith
    change (n : ℝ) / (d + 1) - 1 ≤ Y
    linarith

/-- The sum of the sizes of any collection of fine labels that are multiples of
`e` is bounded by the one physical zero-label count at modulus `e`. -/
theorem sum_labelMembers_le_coarse_zero {S : AddSubmonoid ℕ} {E d e : ℕ}
    (hed : e ∣ d) (A : Finset (ZMod d)) (hA : ∀ r ∈ A, e ∣ r.val) :
    ∑ r ∈ A, (labelMembers S E d r).card ≤ (labelMembers S E e 0).card := by
  classical
  let T := (Finset.Icc 1 E).filter (· ∈ S)
  have heq (r : ZMod d) : labelMembers S E d r = T.filter (fun z : ℕ => (z : ZMod d) = r) := by
    ext z
    simp only [mem_labelMembers, T, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  simp_rw [heq]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzT, hzA⟩ := Finset.mem_filter.mp hz
  obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hzT
  have hmod : e ∣ z := by
    have h := hA _ hzA
    rw [ZMod.val_natCast] at h
    exact ((Nat.mod_modEq z d).dvd_iff hed).mp h
  exact mem_labelMembers.mpr ⟨(Finset.mem_Icc.mp hzI).1, (Finset.mem_Icc.mp hzI).2,
    hzS, (ZMod.natCast_eq_zero_iff _ _).mpr hmod⟩

end Erdos361
