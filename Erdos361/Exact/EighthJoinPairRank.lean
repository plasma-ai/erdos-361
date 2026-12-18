module

public import Erdos361.Exact.EighthJoinData
import all Erdos361.UpperBound.Rows.Row17.RankProfile
import Erdos361.UpperBound.General.Rank
import Erdos361.UpperBound.General.RankProfilePacking
import Erdos361.Certificates.T7CapRanks.Indices
import Erdos361.Certificates.T7CapRanks.Large
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict rank bounds for the pair cap at twenty-three sixtieths -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Certificates.T7CapRanks

/-- Keep a common strict margin in the finite and large-order bounds. -/
private theorem eighth_join_rational {e m : ℕ} {z : ℕ → ℚ}
    (he : Odd e) (h17 : 17 ≤ e) (hno : ¬ e ∣ 105) (hm : 2 * m + 1 ≤ e)
    (hl : ∀ j, 1 ≤ j → j ≤ m → 1 / 24 ≤ z j) (hr : RankBound e m z) :
    (23 / 60 - 1 / 24 + ∑ j ∈ Finset.Icc 1 m, (23 / 60 - z j)) / e ≤ 83 / 1000 := by
  by_cases h199 : e ≤ 199
  · have h21 : e ≠ 21 := by rintro rfl; exact hno (by decide)
    have h35 : e ≠ 35 := by rintro rfl; exact hno (by decide)
    have h105 : e ≠ 105 := by rintro rfl; exact hno (by decide)
    have hmem : e ∈ Kernel.indexRange := by
      rw [Kernel.indexRange, List.mem_filter, List.mem_range']
      refine ⟨⟨(e - 17) / 2, by omega, ?_⟩, ?_⟩
      · obtain ⟨k, hk⟩ := he
        omega
      · simp [show Nat.beq e 21 = false from beq_eq_false_iff_ne.mpr h21,
          show Nat.beq e 35 = false from beq_eq_false_iff_ne.mpr h35,
          show Nat.beq e 105 = false from beq_eq_false_iff_ne.mpr h105]
    rw [← indices_e] at hmem
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hmem
    exact (indexOK_sound (List.all_eq_true.mp indices_ok r hr') (by omega) (by decide)
      hm hl hr).trans (by norm_num)
  · have h201 : 201 ≤ e := by obtain ⟨k, hk⟩ := he; omega
    exact (bound_large he h201 hm hl hr).trans (by norm_num)

/-- Round each first occupied height upwards by less than 1/10000.
This preserves the rank constraints and costs less than the strict
margin even if every label is occupied. -/
theorem eighth_join_pair_rank {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) (ha : 1 / 24 ≤ a)
    {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (he : Odd e) (h17 : 17 ≤ e) (hno : ¬ e ∣ 105)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hc : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (11 / 24)) : False := by
  classical
  let _ : NeZero e := ⟨he.pos.ne'⟩
  have hs : 0 ≤ (23 : ℝ) / 60 := by norm_num
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  obtain ⟨m, r, hpos, hinj, hcover, hsort⟩ := Row17.exists_sortedLabels μ lam
  have hm := Row17.supportSize_le_of_halfTails D.hP hL hs (by norm_num) hb
    hc hcard hmiss htail hpos hinj
  have hpack := profileLabelMass_le_packing D.hP hL hs ha (by norm_num) r hpos hinj hcover
  have hround (j : ℕ) : ∃ q : ℚ, lam (r j) < q ∧ (q : ℝ) < lam (r j) + 1 / 10000 :=
    exists_rat_btwn (by linarith)
  choose z hlo hhi using hround
  have hlow (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ m) : 1 / 24 ≤ z j := by
    have h := ha.trans (labelPacking he.pos D.hP hs hL (hpos j (Finset.mem_Icc.mpr ⟨hj, hj'⟩)).2).2
    exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact h.trans (hlo j).le)
  have hr : RankBound e m z := by
    intro k js hjs hpass
    have hw := one_sub_tail_le_rankLabelScales D.hP hL hs hb C hc hcard
      (by norm_num : (0 : ℝ) ≤ 11 / 24) htail r hpos hinj hsort js
      (fun i => Finset.mem_Icc.mpr (hjs i)) (by
        intro d hd hdvd hne
        apply hpass d hd hdvd
        intro hd105
        obtain ⟨n, hn, hbn⟩ := (D.hS.and hb).exists
        apply hne
        rw [← hbn, ZMod.cast_natCast hdvd, ZMod.natCast_eq_zero_iff]
        exact hd105.trans ((by decide : 105 ∣ 4620).trans hn.1))
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact le_trans (by norm_num : (13 : ℝ) / 24 ≤ 1 - 11 / 24)
      (hw.trans (Finset.sum_le_sum fun i _ => (hlo (js i)).le))
  have hcert := eighth_join_rational he h17 hno (by omega) hlow hr
  have hcert' := (Rat.cast_le (K := ℝ)).mpr hcert
  push_cast at hcert'
  rw [div_le_iff₀ (Nat.cast_pos.mpr he.pos)] at hcert'
  have herr := Finset.sum_le_sum (s := Finset.Icc 1 m) fun j _ =>
    (show 23 / 60 - lam (r j) ≤ 23 / 60 - (z j : ℝ) + 1 / 10000 by linarith [hhi j])
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul] at herr
  rw [D.hm] at hpack
  have hme : (m : ℝ) ≤ e := by exact_mod_cast (show m ≤ e by omega)
  linarith only [hpack, hcert', herr, hme, Nat.cast_pos (α := ℝ) |>.mpr he.pos]

end Erdos361.Reciprocal
