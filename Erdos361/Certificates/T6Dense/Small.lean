module

public import Erdos361.Certificates.T6Dense.Sparse
import Erdos361.Certificates.T6Dense.Deep8_4
import Erdos361.Certificates.T6Dense.Deep9_3
import Erdos361.Certificates.T6Dense.Deep13_1
import Erdos361.Certificates.T6Dense.Deep16_4
import Erdos361.Certificates.T6Dense.Deep16_8
import Erdos361.Certificates.T6Dense.Deep17_1
import Erdos361.Certificates.T6Dense.Deep18_6
import Erdos361.Certificates.T6Dense.Deep19_1
import Mathlib.Tactic.NormNum

/-! # Inherited dense support bounds for orders 8 through 19 -/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

private def smallPairs : List (ℕ × ℕ) :=
  [(8, 4), (9, 3), (13, 1), (16, 4), (16, 8), (17, 1), (18, 6), (19, 1)]

private theorem smallPairs_complete : (List.range 20).all (fun d => (List.range 20).all fun b =>
    !((Nat.ble 8 d) && (Nat.blt 0 b) && (Nat.blt b d) &&
      (Nat.beq (Nat.mod d b) 0) && (Nat.beq (Nat.mod b (Nat.gcd d 4620)) 0)) ||
      smallPairs.contains (d, b)) = true := by
  decide +kernel

private theorem checked_width {d b : ℕ} {height : NQ}
    (hheight : height.val = 1 - conductor d) {records : ℕ → List Cert}
    (hcheck : ∀ k, sparseOK d b height (levelsFrom d b [[]] k) (records k) = true)
    {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E)
    (hex : ¬ Exceptional d E) {w : ℕ → ℝ} (hw : WidthsHold d b E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ d * (benchmark : ℝ) + ∑ r ∈ E, w r :=
  anchor_width_of_sparse hheight hcheck hE hadm hex hw
    (initial := []) (suffix := E.sort (· ≤ ·)) (by simp) (by simp)

/-- For the inherited order and target pairs through order 19, the checked support
widths pay the join objective with zero charged at the full cutoff. -/
theorem small_anchor_width {d b : ℕ} (hd₀ : 8 ≤ d) (hd₁ : d ≤ 19)
    (hb₀ : 0 < b) (hb₁ : b < d) (hbd : b ∣ d) (hgcd : d.gcd 4620 ∣ b)
    {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E)
    {w : ℕ → ℝ} (hw : WidthsHold d b E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ d * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp smallPairs_complete d
    (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega))
  have hcond : (Nat.ble 8 d && Nat.blt 0 b && Nat.blt b d &&
      Nat.beq (Nat.mod d b) 0 && Nat.beq (Nat.mod b (Nat.gcd d 4620)) 0) = true := by
    simp [hd₀, hb₀, hb₁]
    exact ⟨Nat.mod_eq_zero_of_dvd hbd, Nat.mod_eq_zero_of_dvd hgcd⟩
  have hp : (d, b) ∈ smallPairs := by simpa [hcond] using hpair
  simp only [smallPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact checked_width (by norm_num [conductor, NQ.val_ofFrac]) deep8_4_ok hE hadm
      (by simp [Exceptional]) hw
  · exact checked_width (by norm_num [conductor, NQ.val_ofFrac]) deep9_3_ok hE hadm
      (by simp [Exceptional]) hw
  · exact checked_width (by norm_num [conductor, NQ.val_ofFrac]) deep13_1_ok hE hadm
      (by simp [Exceptional]) hw
  · exact checked_width (by norm_num [conductor, NQ.val_ofFrac]) deep16_4_ok hE hadm
      (by simp [Exceptional]) hw
  · exact checked_width (by norm_num [conductor, NQ.val_ofFrac]) deep16_8_ok hE hadm
      (by simp [Exceptional]) hw
  · exact checked_width (by norm_num [conductor, NQ.val_ofFrac]) deep17_1_ok hE hadm
      (by simp [Exceptional]) hw
  · exact checked_width (by norm_num [conductor, NQ.val_ofFrac]) deep18_6_ok hE hadm
      (by simp [Exceptional]) hw
  · exact checked_width (by norm_num [conductor, NQ.val_ofFrac]) deep19_1_ok hE hadm
      (by simp [Exceptional]) hw

end Erdos361.Certificates.T6Dense
