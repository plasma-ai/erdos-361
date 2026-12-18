module

public import Erdos361.Exact.FinalPackingArms
public import Erdos361.Certificates.Row24UpperPacking.Cells
public import Erdos361.Certificates.Row24UpperPacking.CornerCapsSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict comparison for the unit donor of index one -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24UpperPacking

private def unitFloor : Certificates.Row24Signed.Form :=
  ⟨17 / 8, -355 / 176, 0, 0, 1057 / 1584 - 1 / 1000000⟩

private def surplusFloor : Certificates.Row24Signed.Form :=
  ⟨1, -4 / 5, 0, 0, 517 / 2100⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem unit_floors : cells.all (fun c =>
    decide (c.s₀ < c.s₁) && c.cornersOK unitFloor &&
      (!c.unitSurplus || c.cornersOK surplusFloor)) = true := by
  decide +kernel

variable {a s p d f : ℝ}

/- In cells with all arms available the stronger floor suffices even without the
three alternatives from the anchor at four ninths. -/
set_option maxHeartbeats 2000000 in
private theorem surplus_score (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (haβ : a ≤ (24 * s - 7) / 33) (haMax : a ≤ 27 / 250)
    (hfloor : 0 ≤ a - 4 * s / 5 + 517 / 2100) (hp : (5 * s - 1) / 11 - a ≤ p)
    (hd : FinalDeficit s a p d) (hf : FinalArm s a p f)
    (h9 : p ≤ (1 - 9 * a - 7 * ((5 * s - 1) / 11 - (24 * s - 7) / 33)) / 9)
    (h10 : p ≤ (26 * a - 5 / 2) / 9)
    (hcost : (5 * s - 1) / 11 ≤ 13 * p / 16 + 3 * (a + d) / 4 + 3 * f / 16 +
      3 * packingTrim s a / 4) : False := by
  unfold FinalArm at hf
  dsimp only at hf
  unfold packingTrim at hcost
  rcases max_choice 0 (3 * s - 1 - 3 * a) with h | h <;> rw [h] at hcost <;>
    rcases hd with rfl | rfl | rfl <;>
    rcases hf with rfl | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ <;> linarith

theorem final_packing_unit_score {c : Cell} (hc : c ∈ cells) (hbox : c.Contains a s)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9)
    (haβ : a ≤ (24 * s - 7) / 33) (haMax : a ≤ 27 / 250)
    (hsur : c.unitSurplus = true ∨ d = 0 ∧ f = a) (hp : (5 * s - 1) / 11 - a ≤ p)
    (hd : FinalDeficit s a p d) (hf : FinalArm s a p f)
    (h9 : p ≤ (1 - 9 * a - 7 * ((5 * s - 1) / 11 - (24 * s - 7) / 33)) / 9)
    (h10 : p ≤ (26 * a - 5 / 2) / 9)
    (hQ : p ≤ (s + (1 / 9 - (5 * s - 1) / 11) - 4 * a -
          2 * ((5 * s - 1) / 11 - (24 * s - 7) / 33)) / 4 ∨
      p ≤ (10 * a + 2 - 7 * (4 / 9 - (1 / 9 - (5 * s - 1) / 11))) / 18 ∨
      p ≤ (1 / 9 - (5 * s - 1) / 11) / 4)
    (hscore : (5 * s - 1) / 11 ≤ 13 * p / 16 + 3 * (a + d) / 4 + 3 * f / 16 +
      packingTrimCost s a (a + p + ((5 * s - 1) / 11 - (24 * s - 7) / 33))) : False := by
  have hcost := hscore.trans (add_le_add_right (packingTrimCost_le _ _ _) _)
  have h := List.all_eq_true.mp unit_floors c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases hsur with hu | ⟨hd₀, hf₀⟩
  · have he := corners_sound hbox h.1.1 (show c.cornersOK surplusFloor = true by
      simpa [hu] using h.2)
    norm_num [surplusFloor, Certificates.Row24Signed.Form.val, packingPoint] at he
    exact surplus_score hs₀ hs₁ haβ haMax (by linarith only [he]) hp hd hf h9 h10 hcost
  subst d f
  have he := corners_sound hbox h.1.1 h.1.2
  norm_num [unitFloor, Certificates.Row24Signed.Form.val, packingPoint] at he
  unfold packingTrim at hcost
  rcases max_choice 0 (3 * s - 1 - 3 * a) with h | h <;> rw [h] at hcost <;>
    rcases hQ with hQ | hQ | hQ <;> linarith only [hcost, he, hs₀, hs₁, haβ, haMax, hp, h9, h10, hQ]


end Erdos361.Reciprocal
