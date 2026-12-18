module

public import Erdos361.UpperBound.Vosper
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Abel

/-! # Tripled supports of prime order in the  search

At each prime order in the deep tripled gate the order is `3 * |C| - 1`.
Cauchy–Davenport forces `C + C` to be extremal, so Vosper accounts for every core
by a progression. The omitted target is the next element of its tripled progression.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361

open Vosper

/-- If the prime order is one less than three times the core rank and the third
power omits `b`, the core is a progression and `b` is the only missing term. -/
theorem g29_primeCore {p : ℕ} (hp : p.Prime) {C : Finset (ZMod p)} (hc : 2 ≤ C.card)
    (hsize : p + 1 = 3 * C.card) {b : ZMod p} (hb : b ∉ (C + C) + C) :
    ∃ a d : ZMod p, d ≠ 0 ∧ C = apSegment a d C.card ∧ b = a + a + a + (p - 1) • d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hC := Finset.card_pos.mp (by omega : 0 < C.card)
  have hCC : (C + C).Nonempty := by
    obtain ⟨x, hx⟩ := hC
    exact ⟨x + x, Finset.mem_add.mpr ⟨x, hx, x, hx, rfl⟩⟩
  have ht : ((C + C) + C).card < p := by
    simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hb
  have hlo := ZMod.cauchy_davenport hp hC hC
  have hhi := ZMod.cauchy_davenport hp hCC hC
  rw [min_eq_right (by omega)] at hlo
  have hsum := (min_le_iff.mp hhi).resolve_left (not_le.mpr ht)
  have heq : (C + C).card = 2 * C.card - 1 := by omega
  obtain ⟨a, d, hd, hCeq⟩ := vosper_self hp hc heq (by omega)
  refine ⟨a, d, hd, hCeq, ?_⟩
  have hn : 1 ≤ C.card := by omega
  have hdlen : 1 ≤ C.card + C.card - 1 := by omega
  have htriple : (C + C) + C = apSegment (a + a + a) d (p - 1) := by
    conv_lhs => rw [hCeq]
    rw [apSegment_add_apSegment _ _ _ hn hn, apSegment_add_apSegment _ _ _ hdlen hn]
    congr 1
    omega
  have hmem : b ∈ Finset.univ \ apSegment (a + a + a) d (p - 1) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htriple ▸ hb⟩
  rw [compl_apSegment hp hd (by omega), show p - (p - 1) = 1 by omega] at hmem
  obtain ⟨i, hi, rfl⟩ := mem_apSegment.mp hmem
  have : i = 0 := by omega
  simp [this]

end Erdos361
