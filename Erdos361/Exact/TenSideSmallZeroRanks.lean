module

public import Erdos361.UpperBound.Rows.Row26.TripledPair
import all Erdos361.UpperBound.Rows.Row26.TripledPair
import Erdos361.UpperBound.Anchors.A15.TripledQuotient
import Erdos361.UpperBound.Rows.T6.PrimePowerTriples
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-!
# A finite rate below 48/133

The smaller rate 35/97 gives a strict excess even at 133/440.
The Kneser inequalities force the order below fifty. For these
orders integrality recovers the original strict rank comparison.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared A15 Row26

theorem ten_finite_tripled_quotient {S : AddSubmonoid ℕ} {n x T V : ℕ}
    (hn : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hclass : 4620 ∣ n)
    (hbudget : 3 * (T + V) + 1 ≤ n + x)
    (hviol : (35 / 97 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    ∃ e, e < 51 ∧ ¬ e ∣ 4620 ∧ ActualTripledQuotient S n x e T V ∧
      let X := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
      let Y := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
      TripledRanks e (X + Y).card (X.card + Y.card) ∧ 48 * e < 133 * (X.card + Y.card) := by
  obtain ⟨e, hQ⟩ := exists_actualTripledQuotient hn hx hx₀ hbudget
  have hrecord := hQ
  obtain ⟨he₀, he, hmiss, haper, -⟩ := hQ
  have : NeZero x := ⟨hx₀.ne'⟩
  have : NeZero e := ⟨he₀.ne'⟩
  let π := (ZMod.castHom he (ZMod e)).toAddMonoidHom
  let X := (rowResidues S x T).image π
  let Y := (rowResidues S x V).image π
  have hX : (0 : ZMod e) ∈ X := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, map_zero _⟩
  have hY : (0 : ZMod e) ∈ Y := Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, map_zero _⟩
  have hC : (0 : ZMod e) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
  change (n : ZMod e) ∉ tripled X Y at hmiss
  change Aperiodic (tripled X Y) at haper
  have he4620 : ¬ e ∣ 4620 := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)] at hmiss
    have h₂ : (0 : ZMod e) ∈ (X + Y) + (X + Y) := Finset.mem_add.mpr ⟨0, hC, 0, hC, zero_add _⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, h₂, 0, hC, zero_add _⟩)
  have hXc := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective he) (rowResidues S x T)
  have hYc := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective he) (rowResidues S x V)
  simp only [ZMod.card] at hXc hYc
  have hcx : (e : ℝ) * (rowResidues S x T).card ≤ (X.card : ℝ) * x := by
    rw [mul_comm (e : ℝ)]
    exact_mod_cast hXc
  have hcy : (e : ℝ) * (rowResidues S x V).card ≤ (Y.card : ℝ) * x := by
    rw [mul_comm (e : ℝ)]
    exact_mod_cast hYc
  have hslots : 35 * e < 97 * (X.card + Y.card) := by
    have h := mul_lt_mul_of_pos_left hviol (show (0 : ℝ) < e by exact_mod_cast he₀)
    have h' : (35 * (e : ℝ)) * x < (97 * ((X.card : ℝ) + Y.card)) * x := by
      linarith only [h, hcx, hcy]
    exact_mod_cast (lt_of_mul_lt_mul_right h' (Nat.cast_nonneg x))
  obtain ⟨hr, hk⟩ := tripled_rank_bounds ⟨0, hX⟩ ⟨0, hY⟩ haper hmiss
  have hel : e < 51 := by omega
  have hlarge : 48 * e < 133 * (X.card + Y.card) := by omega
  refine ⟨e, hel, he4620, hrecord, ?_, hlarge⟩
  change TripledRanks e (X + Y).card (X.card + Y.card)
  have hcap : 48 * e < 133 * ((e + 1) / 3 + 1) := by omega
  have hn₃ := (by decide : 3 ∣ 4620).trans hclass
  rcases check_tripled_order ⟨e, hel⟩ he₀ he4620 hcap with h8 | h9 | h27 | ⟨hord, hsat⟩
  · exact Or.inl h8
  · change e = 9 at h9
    subst e
    exact (hmiss (no_order9_core (X + Y) hn₃ (by omega))).elim
  · change e = 27 at h27
    subst e
    exact (hmiss (no_order27_core (X + Y) hn₃ (by omega))).elim
  · change 133 * ((e + 1) / 3) ≤ 48 * e at hsat
    exact Or.inr ⟨hord, by omega, by omega⟩

end Erdos361.Reciprocal
