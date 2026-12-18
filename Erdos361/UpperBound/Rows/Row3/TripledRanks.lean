module

public import Erdos361.UpperBound.Anchors.A15.TripledQuotient

import Erdos361.UpperBound.Rows.T6.PrimePowerTriples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Row 3: the finite quotient ranks of the tripled pair

A strict finite violation of the rate `24/67` on multiples of `60060` has an actual tripled
quotient of order `e < 54` not dividing `60060`. Orders 9 and 27 have no core that omits a
multiple of 3. Order 8 is left as it is; every other order is rank-saturated. -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row3

open A15 Shared

/-- The rank-saturated orders of row 3's tripled pair, other than 9 and 27. -/
def tripledOrders : List ℕ := [16, 17, 18, 19, 23, 24, 25, 29, 32, 36, 38, 41, 47, 50, 53]

private theorem tripled_rank_cases : ∀ e : Fin 54,
    0 < e.val → ¬ e.val ∣ 60060 → 24 * e.val < 67 * ((e.val + 1) / 3 + 1) →
    (e.val = 8 ∨ e.val = 9 ∨ e.val = 27 ∨ e.val ∈ tripledOrders) ∧
      (e.val = 8 ∨ 67 * ((e.val + 1) / 3) ≤ 24 * e.val) := by
  decide +kernel

/-- A strict finite violation of the rate `24/67` gives an actual quotient of order 8, or a
saturated actual quotient of an order in `tripledOrders`. The estimate is in units of the
actual period and does not require a positive limiting scale. -/
theorem exists_tripledQuotient {S : AddSubmonoid ℕ} {n y T V : ℕ}
    (hn : n ∉ S) (h60060 : 60060 ∣ n) (hy : y ∈ S) (hy₀ : 0 < y) (hb : 3 * (T + V) + 1 ≤ n + y)
    (hviol : 24 * y < 67 * ((rowResidues S y T).card + (rowResidues S y V).card)) :
    ∃ e, ActualTripledQuotient S n y e T V ∧ (e = 8 ∨ e ∈ tripledOrders ∧
      let X := (rowResidues S y T).image (ZMod.cast : ZMod y → ZMod e)
      let Y := (rowResidues S y V).image (ZMod.cast : ZMod y → ZMod e)
      (X + Y).card = (e + 1) / 3 ∧ X.card + Y.card = (X + Y).card + 1) := by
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
  have hediv : ¬ e ∣ 60060 := by
    intro hh
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hh.trans h60060)] at hmiss
    have h₂ : (0 : ZMod e) ∈ (X + Y) + (X + Y) := Finset.mem_add.mpr ⟨0, hC₀, 0, hC₀, by simp⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, h₂, 0, hC₀, by simp⟩)
  have hX := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective hey) (rowResidues S y T)
  have hY := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective hey) (rowResidues S y V)
  simp only [ZMod.card] at hX hY
  have hleft := Nat.mul_lt_mul_of_pos_right hviol he
  have hs : 67 * ((rowResidues S y T).card + (rowResidues S y V).card) * e ≤
      (67 * (X.card + Y.card)) * y := by
    rw [mul_assoc, Nat.add_mul, mul_assoc, Nat.add_mul]
    exact Nat.mul_le_mul_left _ (add_le_add hX hY)
  have hcard : 24 * e < 67 * (X.card + Y.card) := by
    apply Nat.lt_of_mul_lt_mul_right (a := y)
    calc
      24 * e * y = 24 * y * e := Nat.mul_right_comm _ _ _
      _ < _ := hleft.trans_le hs
  obtain ⟨hc, hr⟩ := tripled_rank_bounds ⟨0, hX₀⟩ ⟨0, hY₀⟩ haper hmiss
  have hlt : e < 54 := by omega
  obtain ⟨hcase, hsat⟩ := tripled_rank_cases ⟨e, hlt⟩ he hediv (by
    change 24 * e < 67 * ((e + 1) / 3 + 1)
    omega)
  change e = 8 ∨ e = 9 ∨ e = 27 ∨ e ∈ tripledOrders at hcase
  change e = 8 ∨ 67 * ((e + 1) / 3) ≤ 24 * e at hsat
  refine ⟨e, hQ, ?_⟩
  rcases hcase with rfl | rfl | rfl | hcase
  · exact Or.inl rfl
  · exact False.elim (hmiss (no_order9_core (X + Y) ((by decide : 3 ∣ 60060).trans h60060)
      (by omega)))
  · exact False.elim (hmiss (no_order27_core (X + Y) ((by decide : 3 ∣ 60060).trans h60060)
      (by omega)))
  · rcases hsat with rfl | hsat
    · exact Or.inl rfl
    · have hcore : (X + Y).card = (e + 1) / 3 := by omega
      have hinputs : X.card + Y.card = (X + Y).card + 1 := by omega
      exact Or.inr ⟨hcase, hcore, hinputs⟩

end Erdos361.Row3
