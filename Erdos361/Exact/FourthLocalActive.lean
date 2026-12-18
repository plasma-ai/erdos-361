module

public import Erdos361.Exact.HalfExact
import Erdos361.Exact.BandCountLower
import Erdos361.Exact.BandCountMiddle
import all Erdos361.Exact.BandCountTop
import Erdos361.Exact.BandHighBoundary
import Erdos361.Exact.BandHighLow
import Erdos361.Exact.BandHighLower
import Erdos361.Exact.BandHighSplit
import Erdos361.Exact.OuterPairs

/-!
# The active fourth-band interval from 7/30 to one quarter

The reflected target for four upper terms can exceed the width of
their interval. In that case the original target lies in the range
of the dense interval sum estimate. The resulting prefix bound
also controls the number of empty complementary pairs.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem fourth_active_correction {n N : ℕ} (hn : 100000000 ≤ n)
    (hl : 7 * n ≤ 30 * (N + 1)) :
    1000 * triangularInverse (n - 4 * N + 5) ≤ n := by
  let L := triangularInverse (n - 4 * N + 5)
  change 1000 * L ≤ n
  by_contra! h
  have htri : L * (L + 1) / 2 ≤ n - 4 * N + 5 := (triangularInverse_spec _).1
  have := Nat.mul_le_mul_left L (show 2000 ≤ L + 1 by omega)
  omega

/-- The order-four interval constructions at both cutoffs. -/
theorem fourth_active_lower {n N : ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (hl : 7 * n ≤ 30 * (N + 1)) (hu : 4 * N ≤ n) :
    N - n / 5 + 2 + triangularInverse (n - 4 * N + 5) ≤ intervalMaximumSize N n ∧
    n / 2 - n / 5 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have h5 : n = (4 + 1) * (n / 5) := by omega
  have hL := fourth_active_correction hn hl
  have htri := (triangularInverse_spec (n - 4 * N + 5)).1
  have hlow := band_lower (k := 4) (L := triangularInverse (n - 4 * N + 5))
    (by decide) h5 (by omega) (by omega) hu (by omega) (by omega)
  exact ⟨by omega, band_high_lower (by decide : 3 ≤ 4) h5 (by omega) (by omega) hu⟩

/-- Too many low terms give a prefix whose complement is realized
by four terms above v, either by reflection or by density. -/
private theorem fourth_active_top {n N v z B h : ℕ} {A E : Finset ℕ}
    (ha : Avoids A n) (hE : E ⊆ A) (he : E ⊆ Icc 1 (z + B)) (hv : z + B ≤ v)
    (hz : n = 4 * N + z) (hh : h = N - v - (A ∩ Ioc v N).card)
    (hwidth : 16 * (h + 4) + 4 ≤ N - v)
    (hroom : 2 * z + 4 * h + 6 + B + 4 * (v + h + 4) ≤ n) :
    E.card ≤ h + triangularInverse (z + 5) := by
  by_contra! hmany
  have htri := (triangularInverse_spec (z + 5)).2
  obtain ⟨S, hS, hlo, hhi⟩ := band_prefix (by decide : 2 ≤ 4) he hmany (by omega)
  have hsmall (x : ℕ) (hx : x ∈ S) : x ≤ v := (mem_Icc.mp (he (hS hx))).2.trans hv
  by_cases hr : 4 + (∑ x ∈ S, x) - z ≤ N - v
  · exact band_reflection (by decide : 2 ≤ 4) ha (hS.trans hE) hsmall
      inter_subset_left inter_subset_right hh (by omega) hr (by omega)
  obtain ⟨T, hT, -, hsum⟩ := exists_dense_interval_sum (by decide : 2 ≤ 4) hh
    (s := n - ∑ x ∈ S, x) (by omega) (by omega)
  have hd : Disjoint S T := disjoint_left.mpr fun x hx hy =>
    (mem_Ioc.mp (mem_inter.mp (hT hy)).2).1.not_ge (hsmall x hx)
  apply ha (S ∪ T) (mem_powerset.mpr (union_subset (hS.trans hE) (hT.trans inter_subset_left)))
  rw [sum_union hd, hsum]
  omega

/-- A dense upper interval gives the sharp lower-cutoff bound. -/
theorem fourth_active_upper {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (_hn : 100000000 ≤ n)
    (hl : 7 * n ≤ 30 * (N + 1)) (hu : 4 * N ≤ n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hholes : 100000000 * ((Ioc (n / 5) N \ A).card + 1) ≤ n) :
    A.card ≤ N - n / 5 + 2 + triangularInverse (n - 4 * N + 5) := by
  let H := (Ioc (n / 5) N \ A).card
  let B := 4 * (4 * (H + 4) + 2)
  let z := n - 4 * N
  let v := n / 5 + 4 * B
  let h := N - v - (A ∩ Ioc v N).card
  let E := A ∩ Icc 1 (z + B)
  let C := A ∩ Ioc (z + B) v
  change 100000000 * (H + 1) ≤ n at hholes
  have hB : 100000 * B ≤ n := by unfold B; omega
  have hz : n = 4 * N + z := (Nat.add_sub_of_le hu).symm
  have hv : v = n / 5 + 4 * B := rfl
  have hH : H = N - n / 5 - (A ∩ Ioc (n / 5) N).card := by
    have hcount := card_sdiff_add_card_inter (Ioc (n / 5) N) A
    rw [Nat.card_Ioc, inter_comm] at hcount
    unfold H
    omega
  have hh : h ≤ H := by
    have hcount := card_sdiff_add_card_inter (Ioc v N) A
    rw [Nat.card_Ioc, inter_comm] at hcount
    have hsub : Ioc v N \ A ⊆ Ioc (n / 5) N \ A :=
      sdiff_subset_sdiff (Ioc_subset_Ioc (by omega) le_rfl) (Subset.refl _)
    have := card_le_card hsub
    unfold H h
    omega
  have htop := fourth_active_top (B := B) (v := v) (h := h) (E := E) ha
    inter_subset_left inter_subset_right (by omega) hz rfl (by omega) (by omega)
  have hmiddle := band_middle_card_le (k := 4) (C := C) (B := B) (v := v)
    (by decide) (by omega) hz.le ha inter_subset_left (fun _ hx =>
      let h := mem_Ioc.mp (mem_inter.mp hx).2
      mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt h.1, h.2⟩) hH rfl rfl
    (fun _ hx => (mem_Ioc.mp (mem_inter.mp hx).2).1.le)
  have hsub : A ⊆ E ∪ C ∪ (A ∩ Ioc v N) := by
    intro x hx
    obtain ⟨hx₁, hxN⟩ := mem_Icc.mp (hA hx)
    rcases le_or_gt x v with h | h
    · apply mem_union_left
      rcases le_or_gt x (z + B) with h' | h'
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, mem_Icc.mpr ⟨hx₁, h'⟩⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_Ioc.mpr ⟨h', h⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, mem_Ioc.mpr ⟨h, hxN⟩⟩)
  have hcount := (card_le_card hsub).trans (card_union_le _ _)
  have := card_union_le E C
  have hsize : (A ∩ Ioc v N).card ≤ N - v := by
    simpa only [Nat.card_Ioc] using card_le_card (show A ∩ Ioc v N ⊆ Ioc v N from inter_subset_right)
  unfold h z at htop
  omega

set_option maxRecDepth 4096 in
private theorem fourth_active_room {n N B : ℕ} (hl : 7 * n ≤ 30 * (N + 1))
    (hu : 4 * N ≤ n) (hn : 100000000 ≤ n) (hB : 100000 * B ≤ n) :
    N + 2 * (n - 4 * N + B) + 2 * B ≤ 2 * (n / 5) ∧
    N + 2 * (n - 4 * N + B) ≤ n / 2 ∧
    (4 + 1) * B + B ≤ n / (4 + 1) ∧
    n / (4 + 1) + 4 * B + 4 ≤ N - n / 100 := by
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- In a competitive reflected set the prefix count bounds the
number of empty pairs. The charges from low terms then leave room
for the exact boundary count. -/
theorem fourth_active_upper_high {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (hl : 7 * n ≤ 30 * (N + 1)) (hu : 4 * N ≤ n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hholes : 100000000 * ((Ioc (n / 5) N \ A).card + 1) ≤ n) :
    A.card ≤ n / 2 - n / 5 + 1 := by
  let u := n / 5
  let H := (Ioc u N \ A).card
  let B := 4 * (4 * (H + 4) + 2)
  let z := n - 4 * N
  let W := N + 2 * (z + B)
  let S := n / 100
  have heven : n = 2 * (n / 2) := by omega
  have hz : n = 4 * N + z := (Nat.add_sub_of_le hu).symm
  have hB : 100000 * B ≤ n := by
    change 100000000 * (H + 1) ≤ n at hholes
    unfold B
    omega
  have hH : H = N - u - (A ∩ Ioc u N).card := by
    have hcount := card_sdiff_add_card_inter (Ioc u N) A
    rw [Nat.card_Ioc, inter_comm] at hcount
    unfold H
    omega
  obtain ⟨hW, hh, hsmall, hwide⟩ := fourth_active_room hl hu hn hB
  change W + 2 * B ≤ 2 * u at hW
  change W ≤ n / 2 at hh
  have hN : N < W := by unfold W B; omega
  have hgap := band_high_gap (by decide : 3 ≤ 4) (by unfold u; omega) hz ha hH (B := B) rfl W hW
  have hlow (x : ℕ) (hx : x = 0 ∨ x ∈ A) (hsmall : x ≤ z + B) :=
    band_high_low heven hx (N := N) (by omega) (by unfold B; omega) (by unfold W; omega) hh ha hgap
  by_contra! hlarge
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have hpref : (A ∩ Icc 1 N).card ≤ N - n / 5 + 2 + triangularInverse (n - 4 * N + 5) := by
    apply fourth_active_upper hd hn hl hu inter_subset_right
    · exact fun C hC => ha C (mem_powerset.mpr ((mem_powerset.mp hC).trans inter_subset_left))
    have heq : Ioc (n / 5) N \ (A ∩ Icc 1 N) = Ioc (n / 5) N \ A := by
      ext x
      rw [mem_sdiff, mem_sdiff]
      exact and_congr_right fun hx => by
        have hxN : x ∈ Icc 1 N := mem_Icc.mpr
          ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2⟩
        simp only [mem_inter, hxN, and_true]
    rw [heq]
    exact hholes
  have hsep (x : ℕ) (hx : x ∈ A) (hxS : S < x) : u < x + B := by
    by_cases hxz : z + B ≤ x
    · exact band_no_intermediate (by decide : 2 ≤ 4) (by unfold u; omega)
        hz.le ha hx hH rfl hxz
    have htail := (hlow x (Or.inr hx) (le_of_not_ge hxz)).trans
      (card_le_card (monotone_filter_left _ (show Ioo N W ⊆ Ioc N (n / 2) from fun y hy =>
        mem_Ioc.mpr ⟨(mem_Ioo.mp hy).1, (mem_Ioo.mp hy).2.le.trans hh⟩)))
    have hmiss : Ioc (N - S) N \ A ⊆ Ioc u N \ A :=
      sdiff_subset_sdiff (Ioc_subset_Ioc (by unfold S u; omega) le_rfl) (Subset.refl _)
    have hsel : Ioc (N - S) N ∩ A ⊆ A ∩ Ioc (N - x) N := by
      rw [inter_comm]
      exact inter_subset_inter (Subset.refl _) (Ioc_subset_Ioc (by omega) le_rfl)
    have htotal := card_sdiff_add_card_inter (Ioc (N - S) N) A
    rw [Nat.card_Ioc] at htotal
    have := card_le_card hmiss
    have := card_le_card hsel
    have := fourth_active_correction hn hl
    unfold S u at *
    omega
  apply hlarge.not_ge
  apply band_high_split (S := S) heven hN hh (by unfold S; omega) hA ha
  · intro x hx hsmall
    by_cases hxz : x ≤ z + B
    · exact hlow x hx hxz
    rcases hx with rfl | hx
    · omega
    have := band_no_intermediate (by decide : 2 ≤ 4) (by unfold u; omega)
      hz.le ha hx hH (B := B) rfl (by omega)
    unfold S u at *
    omega
  · intro V hV _
    apply band_high_boundary (k := 4) (by decide) rfl heven _
      hsmall (hwide.trans hV) hW ha hsep
    simp [show n % 5 = 0 by omega]

end Erdos361.Reciprocal
