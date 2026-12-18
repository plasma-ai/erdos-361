module

public import Erdos361.UpperBound.Anchors.A15.TripledQuotient

import Erdos361.UpperBound.Rows.T6.PrimePowerTriples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Finite quotient ranks for the small-scale tripled pair -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row20

open A15 Shared

/-- The two small-scale tripled rates used before the ordinary short range. -/
inductive SmallTripledRate
  | tiny
  | small

/-- The integer numerator of the pair rate. -/
def SmallTripledRate.numerator : SmallTripledRate → ℕ
  | .tiny => 13
  | .small => 3

/-- The positive integer denominator of the pair rate. -/
def SmallTripledRate.denominator : SmallTripledRate → ℕ
  | .tiny => 34
  | .small => 8

/-- The surviving rank-saturated orders after excluding the order-nine core. -/
def SmallTripledRate.orders : SmallTripledRate → List ℕ
  | .tiny => [8, 11, 13, 17, 18, 23, 26]
  | .small => [8, 11, 13, 17, 18, 23, 26, 29]

private theorem tiny_rank_cases : ∀ e : Fin 28,
    0 < e.val → ¬ e.val ∣ 420 → 13 * e.val < 34 * ((e.val + 1) / 3 + 1) →
    (e.val = 9 ∨ e.val ∈ SmallTripledRate.tiny.orders) ∧ 34 * ((e.val + 1) / 3) ≤ 13 * e.val := by
  decide +kernel

private theorem small_rank_cases : ∀ e : Fin 33,
    0 < e.val → ¬ e.val ∣ 420 → 3 * e.val < 8 * ((e.val + 1) / 3 + 1) →
    (e.val = 9 ∨ e.val ∈ SmallTripledRate.small.orders) ∧ 8 * ((e.val + 1) / 3) ≤ 3 * e.val := by
  decide +kernel

private theorem rounded_rank {rate : SmallTripledRate} {e r k : ℕ}
    (he : 0 < e) (hd : ¬ e ∣ 420) (hr : r ≤ (e + 1) / 3) (hk : k ≤ r + 1)
    (hviol : rate.numerator * e < rate.denominator * k) :
    (e = 9 ∨ e ∈ rate.orders) ∧ r = (e + 1) / 3 ∧ k = r + 1 := by
  cases rate
  · have hviol' : 13 * e < 34 * k := hviol
    have hlt : e < 28 := by omega
    have hlarge : 13 * e < 34 * ((e + 1) / 3 + 1) := by omega
    obtain ⟨he', hq⟩ := tiny_rank_cases ⟨e, hlt⟩ he hd hlarge
    change 34 * ((e + 1) / 3) ≤ 13 * e at hq
    exact ⟨he', by omega, by omega⟩
  · have hviol' : 3 * e < 8 * k := hviol
    have hlt : e < 33 := by omega
    have hlarge : 3 * e < 8 * ((e + 1) / 3 + 1) := by omega
    obtain ⟨he', hq⟩ := small_rank_cases ⟨e, hlt⟩ he hd hlarge
    change 8 * ((e + 1) / 3) ≤ 3 * e at hq
    exact ⟨he', by omega, by omega⟩

/-- A strict finite violation of either small-scale rate gives a saturated
actual quotient in the corresponding finite list. The estimate is in units
of the actual period and does not require a positive limiting scale. -/
theorem exists_smallTripledQuotient {S : AddSubmonoid ℕ} {n y T V : ℕ} (rate : SmallTripledRate)
    (hn : n ∉ S) (h420 : 420 ∣ n) (hy : y ∈ S) (hy₀ : 0 < y) (hb : 3 * (T + V) + 1 ≤ n + y)
    (hviol : rate.numerator * y < rate.denominator *
      ((rowResidues S y T).card + (rowResidues S y V).card)) :
    ∃ e ∈ rate.orders, ActualTripledQuotient S n y e T V ∧
      let X := (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)
      let Y := (rowResidues S y V).image (ZMod.cast : ZMod y → ZMod e)
      (X + Y).card = (e + 1) / 3 ∧ X.card + Y.card = (X + Y).card + 1 := by
  obtain ⟨e, hQ⟩ := exists_actualTripledQuotient hn hy hy₀ hb
  have hdata := hQ
  obtain ⟨he, hey, hmiss, haper, -⟩ := hdata
  have : NeZero y := ⟨hy₀.ne'⟩
  have : NeZero e := ⟨he.ne'⟩
  let π := (ZMod.castHom hey (ZMod e)).toAddMonoidHom
  let X := (rowResidues S y T).image π
  let Y := (rowResidues S y V).image π
  have hX₀ : (0 : ZMod e) ∈ X := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, map_zero _⟩
  have hY₀ : (0 : ZMod e) ∈ Y := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, map_zero _⟩
  have hC₀ : (0 : ZMod e) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX₀, 0, hY₀, by simp⟩
  change (n : ZMod e) ∉ tripled X Y at hmiss
  change Aperiodic (tripled X Y) at haper
  have he420 : ¬ e ∣ 420 := by
    intro hh
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hh.trans h420)] at hmiss
    have h₂ : (0 : ZMod e) ∈ (X + Y) + (X + Y) := Finset.mem_add.mpr ⟨0, hC₀, 0, hC₀, by simp⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, h₂, 0, hC₀, by simp⟩)
  have hX := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective hey) (rowResidues S y T)
  have hY := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective hey) (rowResidues S y V)
  simp only [ZMod.card] at hX hY
  have hleft := Nat.mul_lt_mul_of_pos_right hviol he
  have hs : rate.denominator * ((rowResidues S y T).card + (rowResidues S y V).card) * e ≤
      (rate.denominator * (X.card + Y.card)) * y := by
    rw [mul_assoc, Nat.add_mul, mul_assoc, Nat.add_mul]
    exact Nat.mul_le_mul_left _ (add_le_add hX hY)
  have hcard : rate.numerator * e < rate.denominator * (X.card + Y.card) := by
    apply Nat.lt_of_mul_lt_mul_right (a := y)
    calc
      rate.numerator * e * y = rate.numerator * y * e := Nat.mul_right_comm _ _ _
      _ < _ := hleft.trans_le hs
  obtain ⟨hc, hr⟩ := tripled_rank_bounds ⟨0, hX₀⟩ ⟨0, hY₀⟩ haper hmiss
  obtain ⟨hcase, hcore, hinputs⟩ := rounded_rank he he420 hc hr hcard
  rcases hcase with rfl | hcase
  · exact False.elim (hmiss (no_order9_core (X + Y) ((by decide : 3 ∣ 420).trans h420)
      (by have : (X + Y).card = 3 := hcore; omega)))
  · exact ⟨e, hcase, hQ, hcore, hinputs⟩

end Erdos361.Row20
