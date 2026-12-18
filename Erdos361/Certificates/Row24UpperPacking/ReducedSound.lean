module

public import Erdos361.Certificates.Row24UpperPacking.Bridge
public import Erdos361.Certificates.Row24UpperPacking.Reduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the dominating packing arms -/

@[expose] public section

namespace Erdos361.Certificates.Row24UpperPacking

open Row24Signed (Form)
open Erdos361.Row24 (UpperPackingBranch UpperPackingDeficit UpperPackingArm upperPackingDeficitAt packingTrimCost)

private theorem frontier_deficit_val (s a u : ℝ) (e : ℕ) :
    (deficit e).val (packingPoint a s u) = upperPackingDeficitAt s a u e := by
  have hr : shortRank e = repeatRank e := rfl
  simp only [deficit, Row24Signed.Form.val_smul, Row24Signed.Form.val_sub,
    Row24Signed.val_mass, span_val, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_sub,
    Rat.cast_natCast, hr, upperPackingDeficitAt]
  dsimp only [packingPoint]
  ring

private theorem frontier_deficit {s a u d : ℝ} (hd : UpperPackingDeficit s a u d)
    (hW : 0 ≤ s - 4 * a) : ∃ δ ∈ frontierDeficits, d ≤ δ.val (packingPoint a s u) := by
  rcases hd.le_frontier hW with h | h | h
  · exact ⟨.const 0, by simp [frontierDeficits], by simpa using h⟩
  · exact ⟨deficit 9, by simp [frontierDeficits], by rwa [frontier_deficit_val]⟩
  · exact ⟨deficit 11, by simp [frontierDeficits], by rwa [frontier_deficit_val]⟩

private theorem frontier_upper {s a u f : ℝ}
    (hf : UpperPackingArm s a u ((24 * s - 7) / 33) ((5 * s - 1) / 11) f)
    (ha : 0 ≤ a) (hWg : 0 ≤ s - 4 * a - ((5 * s - 1) / 11 - (24 * s - 7) / 33)) :
    ∃ entry ∈ frontierUppers, f ≤ entry.1.val (packingPoint a s u) ∧
      ∀ g ∈ entry.2.toList, 0 ≤ g.val (packingPoint a s u) := by
  rcases hf with rfl | ⟨e, he, k, hk, hr, hj, hu, rfl⟩
  · exact ⟨_, List.mem_cons_self, by simp [packingPoint], by simp⟩
  have he' := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).2
  have hh : halfCount e = Erdos361.halfCount e := by simp [halfCount, Erdos361.halfCount, Nat.even_iff]
  have hk' : k ∈ List.range' 1 8 := by
    have hpos : 1 ≤ Erdos361.halfCount e := by unfold Erdos361.halfCount; split_ifs <;> omega
    simp only [List.mem_range'_1]
    omega
  have hout := List.all_eq_true.mp (List.all_eq_true.mp frontierRanks_ok e (mem_orders.mpr he)) k hk'
  have hvalid : 4 * k + halfCount e ≤ e + 2 ∧ 1 ≤ donorRank e k := ⟨by rwa [hh], hj⟩
  rw [rankDominated, ite_eq_left hvalid] at hout
  obtain ⟨⟨E, K, J⟩, hmem, hcoeff⟩ := List.any_eq_true.mp hout
  obtain ⟨hup, hcap⟩ := of_decide_eq_true hcoeff
  have h₁ : (armCoefficient e k : ℝ) ≤ armCoefficient E K := by exact_mod_cast hup
  have h₂ : (capCoefficient e (donorRank e k) : ℝ) ≤ capCoefficient E J := by exact_mod_cast hcap
  refine ⟨frontierArm E K J, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hmem, rfl⟩), ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right h₁ ha
    have hcoeff' : 4 * (k : ℝ) * a / e = (armCoefficient e k : ℝ) * a := by
      norm_num [armCoefficient, Rat.cast_div, Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
      ring
    simp only [frontierArm, Row24Signed.Form.val_add, Row24Signed.Form.val_smul,
      Row24Signed.val_least, Row24Signed.val_mass, packingPoint, hcoeff']
    exact add_le_add h le_rfl
  · intro g hg
    simp only [frontierArm, Option.toList_some, List.mem_singleton] at hg
    subst g
    have h := mul_le_mul_of_nonneg_right h₂ hWg
    have hcoeff' :
        (fiveSlotRank e k : ℝ) * (s - 4 * a - ((5 * s - 1) / 11 - (24 * s - 7) / 33)) / e =
          (capCoefficient e (donorRank e k) : ℝ) *
            (s - 4 * a - ((5 * s - 1) / 11 - (24 * s - 7) / 33)) := by
      simp [capCoefficient, donorRank, fiveSlotRank, Rat.cast_div, Rat.cast_natCast]
      ring
    rw [hcoeff'] at hu
    simp only [Row24Signed.Form.val_sub, Row24Signed.Form.val_smul, span_val, gap_val,
      Row24Signed.val_mass]
    exact sub_nonneg.mpr (hu.trans h)

/-- A reduced affine program bank certifies both selected upper-band options. -/
theorem score_of_reduced_programs {c : Cell} {a s u b d f : ℝ}
    (hsound : ∀ p ∈ c.reducedPrograms,
      (∀ g ∈ p.constraints, 0 ≤ g.val (packingPoint a s u)) → 0 ≤ p.goal.val (packingPoint a s u))
    (hbox : c.Contains a s)
    (htrim : if c.zeroTrim then 3 * s - 1 - 3 * a ≤ 0 else 0 ≤ 3 * s - 1 - 3 * a)
    (ha : 0 ≤ a) (hWg : 0 ≤ s - 4 * a - ((5 * s - 1) / 11 - (24 * s - 7) / 33))
    (hgap : 0 ≤ (5 * s - 1) / 11 - (24 * s - 7) / 33)
    (hu : (5 * s - 1) / 11 - a < u)
    (hb : UpperPackingBranch s a ((5 * s - 1) / 11) ((24 * s - 7) / 33) u
      (c.unitSurplus = true ∨ d = 0 ∧ f = a) (c.parity = false) b)
    (hd : UpperPackingDeficit s a u d)
    (hf : UpperPackingArm s a u ((24 * s - 7) / 33) ((5 * s - 1) / 11) f) :
    13 * u / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b ≤ (5 * s - 1) / 11 :=
  score_of_program_arms hsound (frontier_deficit hd (by linarith)) (frontier_upper hf ha hWg)
    hbox htrim hu.le hb

end Erdos361.Certificates.Row24UpperPacking
