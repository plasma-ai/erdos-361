module

public import Erdos361.Exact.TenSideMidMeshRows
import all Erdos361.UpperBound.Rows.Row3.GapMesh
import Erdos361.UpperBound.Rows.Row3.Mesh
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict coverage between the two outer meshes at the order-ten switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal.TenMesh

open Row3 Shared
open Certificates.Row3Gap
open Certificates.Row3Lower (cut goal)

/-- A half-open cover leaves room for strictness at each selected upper endpoint. -/
theorem gap_chain {high : ℚ} (cells : List Cell) (prev : ℚ)
    (h : chainOK high prev cells = true) {a : ℝ} (hlo : (prev : ℝ) ≤ a)
    (hhi : a < (high : ℝ)) :
    ∃ L ∈ cells, (L.lo : ℝ) ≤ a ∧ a < (L.hi : ℝ) := by
  induction cells generalizing prev with
  | nil =>
    simp only [chainOK, decide_eq_true_eq] at h
    exact (hhi.not_ge ((Rat.cast_le.mpr h).trans hlo)).elim
  | cons L rest ih =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases ha : a < (L.hi : ℝ)
    · exact ⟨L, List.mem_cons_self, (Rat.cast_le.mpr h.1.1).trans hlo, ha⟩
    · obtain ⟨K, hK, hk⟩ := ih L.hi h.2 (le_of_not_gt ha)
      exact ⟨K, List.mem_cons_of_mem _ hK, hk⟩

/-- Interpret a checked gap cell once its selected rows have been proved for the standing profile. -/
theorem profile_lt_gap_cell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    {L : Cell} {T : Tree} (hcell : cellOK L = true) (htree : treeOK L T = true)
    (hlo : (L.lo : ℝ) ≤ a) (hhi : a < (L.hi : ℝ))
    (hrows : GapRowsHold L T P a) :
    P (67 / 220) < 3 / 55 := by
  have hc := hcell
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hmin, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  have hloPos : 0 < (L.lo : ℝ) := by
    have h : 0 < L.lo := lt_of_lt_of_le (by norm_num) hmin
    exact_mod_cast h
  have ha := hloPos.trans_le hlo
  have hhiPos := ha.trans hhi
  have hnloa : (nlo L : ℝ) * a < 1 := by
    rw [nlo, Rat.cast_div, Rat.cast_one, div_mul_eq_mul_div, one_mul, div_lt_one hhiPos]
    exact hhi
  have hmono := gapCutoff_mono L ha.le
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  obtain ⟨hcut₀, hcut₁⟩ := gapCutoff_first hcell ha.le
  have hnonneg (x : ℕ) : 0 ≤ gapBin L P a x := by
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (profile_monotone hP.toIsProfile (hmono (Nat.le_succ x))) ha.le)
  have hcase (w : Certificates.Row3Lower.Power) (hw : powerOK L w = true) :
      GapPowerHolds L P a (w, true) ∨ GapPowerHolds L P a (w, false) := by
    simp only [powerOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨-, hp⟩, -⟩, hh⟩, hbudget⟩ := hw
    have ht : 0 ≤ gapCutoff L a (w.index + 1) :=
      ha.le.trans (hcut₁.trans (hmono (by omega)))
    have hb : (w.arity : ℝ) * gapCutoff L a (w.index + 1) ≤ 1 + w.period * a := by
      have h := (Rat.cast_le (K := ℝ)).mpr hbudget
      push_cast at h
      unfold gapCutoff
      nlinarith only [mul_le_mul_of_nonneg_right h ha.le, hnloa.le]
    simpa only [GapPowerHolds, Prod.fst, Prod.snd, eq_self, ite_true, Bool.false_eq_true, ite_false] using
      mesh_power_cases hP (mesh_period hP ha hp) h60060 (by omega) ht hb
  have hsum := tree_sound htree (gapBin L P a) (fun x _ => hnonneg x)
    (fun x _ => gapBin_le_site hP ha hcell x)
    (GapPowerHolds L P a) hcase hrows (by simp)
  rw [show (∑ x ∈ Finset.range L.size, gapBin L P a x) = P (gapCutoff L a L.size) / a by
    rw [sum_gapBin_range, hzero _ hcut₀, zero_div, sub_zero]] at hsum
  have htop : (cut : ℝ) ≤ gapCutoff L a L.size := by
    rw [gapCutoff, edge_cast, sub_self, zero_div, sub_zero, div_mul_eq_mul_div]
    exact (le_div_iff₀ hloPos).2 (mul_le_mul_of_nonneg_left hlo (by norm_num [cut]))
  have hbound : P (cut : ℝ) < (goal : ℝ) := calc
    P (cut : ℝ) ≤ P (gapCutoff L a L.size) := profile_monotone hP.toIsProfile htop
    _ ≤ (goal : ℝ) * ((nlo L : ℝ) * a) := by
      simpa only [mul_assoc] using (div_le_iff₀ ha).mp hsum
    _ < (goal : ℝ) := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hnloa (by norm_num [goal] : 0 < (goal : ℝ))
  norm_num [cut, goal] at hbound
  exact hbound

end Erdos361.Reciprocal.TenMesh
