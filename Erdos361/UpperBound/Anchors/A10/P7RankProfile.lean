module

public import Erdos361.UpperBound.General.Labels
import Erdos361.Certificates.A10.P7Ranks.Cover
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Anchors.A10.P7RankTail
import Erdos361.UpperBound.General.RankProfilePacking
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Packing a P7 profile with a saturated quotient -/

@[expose] public section

open Filter
open scoped BigOperators

namespace Erdos361.A10

open Certificates.A10.P7Ranks (RankRows)

private theorem exists_sortedLabels {e : ℕ} [NeZero e] (μ lam : ZMod e → ℝ) :
    ∃ (m : ℕ) (r : ℕ → ZMod e),
      (∀ j ∈ Finset.Icc 1 m, r j ≠ 0 ∧ 0 < μ (r j)) ∧
      Set.InjOn r (Finset.Icc 1 m) ∧
      (∀ q, q ≠ 0 → 0 < μ q → ∃ j ∈ Finset.Icc 1 m, r j = q) ∧
      ∀ j ∈ Finset.Icc 1 m, ∀ j' ∈ Finset.Icc 1 m, j ≤ j' → lam (r j) ≤ lam (r j') := by
  classical
  let A := (Finset.univ : Finset (ZMod e)).filter fun q => q ≠ 0 ∧ 0 < μ q
  let R : ZMod e → ZMod e → Prop := fun x y => lam x ≤ lam y
  let _ : IsTrans (ZMod e) R := ⟨fun _ _ _ => le_trans⟩
  let _ : Std.Total R := ⟨fun x y => le_total (lam x) (lam y)⟩
  let L := A.toList.insertionSort R
  let r := fun j : ℕ => (L[j - 1]?).getD 0
  have hL : L.Perm A.toList := List.perm_insertionSort R A.toList
  have hnodup := hL.nodup_iff.mpr A.nodup_toList
  have hsorted : L.Pairwise R := List.pairwise_insertionSort R A.toList
  have hidx (j : ℕ) (hj : j ∈ Finset.Icc 1 L.length) : j - 1 < L.length :=
    (Nat.sub_lt (Finset.mem_Icc.mp hj).1 (by decide : 0 < 1)).trans_le (Finset.mem_Icc.mp hj).2
  have hget (j : ℕ) (hj : j ∈ Finset.Icc 1 L.length) : r j = L[j - 1]'(hidx j hj) := by
    change (L[j - 1]?).getD 0 = _
    simp only [List.getElem?_eq_getElem (hidx j hj), Option.getD_some]
  refine ⟨L.length, r, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hget j hj]
    have hjA := Finset.mem_toList.mp (hL.mem_iff.mp (List.getElem_mem (hidx j hj)))
    exact (Finset.mem_filter.mp hjA).2
  · intro j hj j' hj' heq
    rw [hget j hj, hget j' hj'] at heq
    have hi : (⟨j - 1, hidx j hj⟩ : Fin L.length) = ⟨j' - 1, hidx j' hj'⟩ :=
      List.nodup_iff_injective_getElem.mp hnodup heq
    have hn := congrArg Fin.val hi
    have hjp := (Finset.mem_Icc.mp hj).1
    have hjp' := (Finset.mem_Icc.mp hj').1
    change j - 1 = j' - 1 at hn
    omega
  · intro q hq hm
    have hqL : q ∈ L := hL.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hq, hm⟩))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqL
    have hj : i + 1 ∈ Finset.Icc 1 L.length := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact ⟨i+1, hj, by rw [hget _ hj]; simp⟩
  · intro j hj j' hj' hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · rw [hget j hj, hget j' hj']
      have hij : j - 1 < j' - 1 := by have := (Finset.mem_Icc.mp hj).1; omega
      exact List.pairwise_iff_getElem.mp hsorted (j - 1) (j' - 1) (hidx j hj) (hidx j' hj') hij

private theorem smallSupport {e m : ℕ} (he : 7 ≤ e) {z : ℕ → ℝ} (hRows : RankRows e m z) :
    (m : ℝ) / e ≤ 2 / 7 := by
  by_cases hm0 : m = 0
  · norm_num [hm0]
  have hfail := hRows.double_fails (Nat.pos_of_ne_zero hm0)
  push Not at hfail
  obtain ⟨d, hde, hd60, htest⟩ := hfail
  have he0 : 0 < e := by omega
  have hd0 := Nat.pos_of_dvd_of_pos hde he0
  have hd7 := seven_le_of_not_dvd_sixty hd0 hd60
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he0
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  by_cases heq : d = e
  · subst d
    have hm : 7 * m ≤ 2 * e := by
      simp only [halfSupportRank, ite_true, Nat.mul_div_cancel _ he0] at htest
      omega
    have hmR : 7 * (m : ℝ) ≤ 2 * e := by exact_mod_cast hm
    exact (div_le_iff₀ heR).mpr (by linarith)
  · let q := m * d / e
    have hq : 2 * q < (d - 1) / 2 := by simpa only [q, halfSupportRank, ite_eq_right heq] using htest
    have hrest := Nat.mod_lt (m * d) he0
    have hadd := Nat.mod_add_div (m * d) e
    have hprod : m * d < (q + 1) * e := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm q e]
      change (m * d) % e + e * q = m * d at hadd
      omega
    have hprodR : (m : ℝ) * d < ((q : ℝ) + 1) * e := by exact_mod_cast hprod
    have hmul : 7 * (q + 1) ≤ 2 * d := by omega
    have hmulR : 7 * ((q : ℝ) + 1) ≤ 2 * d := by exact_mod_cast hmul
    exact ((div_lt_div_iff₀ heR hdR).mpr hprodR).le.trans ((div_le_iff₀ hdR).mpr (by linarith))

/-- Saturated half-word tails at height at most `31/80` give the uniform score cap
at the fixed cutoff three tenths. -/
theorem p7_ranked_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (ha : 17 / 200 ≤ a) (he : 7 ≤ e) (hodd : Odd e)
    (hno : ¬ e ∣ 60) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hzero : 0 ∈ C) (hcard : 2 * C.card + 1 = e)
    (htail : ∀ c ∈ C, LabelTail U S e c (31 / 80)) : P (3 / 10) ≤ 293 / 5400 := by
  have he0 : 0 < e := by omega
  let _ : NeZero e := ⟨he0.ne'⟩
  have hs : (0 : ℝ) ≤ 3 / 10 := by norm_num
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  obtain ⟨m, r, hpos, hinj, hcover, hmono⟩ := exists_sortedLabels μ lam
  let z := fun j => lam (r j)
  have hclass (d : ℕ) (hde : d ∣ e) (hd : (b.cast : ZMod d) ≠ 0) : ¬ d ∣ 60 := by
    intro hdn
    obtain ⟨n, h60n, hbn⟩ := (h60.and hb).exists
    apply hd
    rw [← hbn, ZMod.cast_natCast hde, (ZMod.natCast_eq_zero_iff n d).mpr (hdn.trans h60n)]
  have hcost (j : ℕ) (hj : j ∈ Finset.Icc 1 m) (h : ℕ)
      (hpass : ∀ d, d ∣ e → ¬ d ∣ 60 → halfSupportRank e d ≤ h * (j * d / e)) :
      (49 / 80 : ℝ) ≤ h * z j := by
    have hword := one_sub_tail_le_rankLabelScales hP hL hs hb C hzero hcard (by norm_num) htail
      r hpos hinj hmono (fun _ : Fin h => j) (fun _ => hj) (fun d _ hde hd => by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
          hpass d hde (hclass d hde hd))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hword
    dsimp only [z]
    linarith
  have hRows : RankRows e m z := by
    refine ⟨fun j hj => ha.trans (labelPacking he0 hP hs hL (hpos j hj).2).2,
      fun j hj h _ hpass => hcost j hj h hpass, ?_⟩
    intro hm hpass
    have hj : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm, le_rfl⟩
    have hbudget := hcost m hj 2 hpass
    have hpack := labelPacking he0 hP hs hL (hpos m hj).2
    have hμ := (hpos m hj).2
    dsimp only [z] at hbudget
    norm_num at hbudget
    linarith
  have hpack := profileLabelMass_le_packing hP hL hs ha (by norm_num : (17 / 200 : ℝ) ≤ 3 / 10)
    r hpos hinj hcover
  change (e : ℝ) * P (3 / 10) ≤ 3 / 10 - 17 / 200 + ∑ j ∈ Finset.Icc 1 m, (3 / 10 - z j) at hpack
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he0
  by_cases hfin : e ≤ 69
  · have hrow := Certificates.A10.P7Ranks.finite_bound he hfin hodd hno hRows
    exact le_of_mul_le_mul_left (hpack.trans hrow) heR
  · have he71 : 71 ≤ e := by obtain ⟨q, hq⟩ := hodd; omega
    have hrow := p7_rank_large he71 hodd (smallSupport he hRows) hRows
    exact (le_of_mul_le_mul_left (hpack.trans hrow) heR).trans (by norm_num)

end Erdos361.A10
