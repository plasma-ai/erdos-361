module

public import Erdos361.Exact.FourthLocalPlateauLow
import Erdos361.Exact.FourthLocalPlateauHighTop
import Erdos361.Exact.OuterPairs
import Mathlib.Data.Finset.Max

/-! # The complementary order-five plateau on the fourth band -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The chains forced by a minimum just below n / 6 miss
the neighborhood of 2n / 5 used to count the upper edge. -/
private theorem fourth_plateau_offsets {A : Finset ℕ} {n N t D d B W : ℕ}
    (heven : n = 2 * (n / 2)) (hn : n = 6 * t + D)
    (hD : 2 * d < D) (hW : t + D ≤ W)
    (hlo : N ≤ 2 * t) (hhi : 2 * t + D + 10 * B < 2 * (n / 5))
    (hfar : 2 * (n / 5) + 10 * B < 3 * t)
    (ha : Avoids A n) (ht : t ∈ A) :
    d ≤ (Icc t W \ A).card +
      ((Ioc N (n / 2) \ Icc (2 * (n / 5) - 10 * B) (2 * (n / 5) + 10 * B)).filter
        (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let H :=
    (Ioc N (n / 2) \ Icc (2 * (n / 5) - 10 * B) (2 * (n / 5) + 10 * B)).filter
      (fun y => y ∉ A ∧ n - y ∉ A)
  let f (x : ℕ) := min (x % t) (D - x % t)
  have hsub : Icc 1 d ⊆ ((Icc t W \ A) ∪ H).image f := by
    intro i hi
    obtain ⟨hi, hid⟩ := mem_Icc.mp hi
    have hmod : (t + i) % t = i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmod' : (t + (D - i)) % t = D - i := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hf (x : ℕ) (hx : x % t = i ∨ x % t = D - i) : f x = i := by
      unfold f
      omega
    apply mem_image.mpr
    by_cases hy : t + i ∈ A
    · by_cases hz : t + (D - i) ∈ A
      · obtain ⟨x, hxlo, hxhi, hx, hx', hr⟩ :=
          band_high_middle_chain (l := 4) ha heven ht hy hz (by omega) (by omega) (by omega)
            (by omega)
        rw [hmod, hmod'] at hr
        have hcut : x ∉ Icc (2 * (n / 5) - 10 * B) (2 * (n / 5) + 10 * B) := by
          intro h
          obtain ⟨hl, hu⟩ := mem_Icc.mp h
          have hm : x % t = x - 2 * t := by
            calc
              _ = (x - 2 * t + 2 * t) % t := by rw [Nat.sub_add_cancel (by omega)]
              _ = _ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        exact ⟨x, mem_union_right _
          (mem_filter.mpr ⟨mem_sdiff.mpr
            ⟨mem_Ioc.mpr ⟨by omega, hxhi.le⟩, hcut⟩, hx, hx'⟩), hf x hr⟩
      · exact ⟨t + (D - i), mem_union_left _
          (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hz⟩), hf _ (Or.inr hmod')⟩
    · exact ⟨t + i, mem_union_left _
        (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hy⟩), hf _ (Or.inl hmod)⟩
  have hcount := ((card_le_card hsub).trans card_image_le).trans
    (card_union_le (Icc t W \ A) H)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcount

/-- Count the middle sites, charging the excess below n / 6 to pairs
that stay outside the interval of radius 10B about 2n / 5. -/
private theorem fourth_plateau_high_middle {n N B W : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hsmall : 100000 * B ≤ n) (hu : 30 * N ≤ 7 * n)
    (hW : W = (n / 6 + n / 5) / 2) (ha : Avoids A n)
    (hsep : ∀ y ∈ A, y ≤ W → B < y → n / 6 < y + B) :
    (A ∩ Ioc B W).card ≤ W - n / 6 + 1 +
      ((Ioc N (n / 2) \ Icc (2 * (n / 5) - 10 * B) (2 * (n / 5) + 10 * B)).filter
        (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let C := A ∩ Ioc B W
  change C.card ≤ _
  by_cases hc : C.Nonempty
  · let t := C.min' hc
    obtain ⟨htA, htI⟩ := mem_inter.mp (min'_mem C hc)
    have htmin : ∀ y ∈ C, t ≤ y := fun _ hy => min'_le _ _ hy
    have hsub : C ⊆ A ∩ Icc t W := fun y hy => mem_inter.mpr
      ⟨(mem_inter.mp hy).1, mem_Icc.mpr
        ⟨htmin y hy, (mem_Ioc.mp (mem_inter.mp hy).2).2⟩⟩
    have hcount := card_le_card hsub
    rcases le_or_gt (n / 6) t with ht | ht
    · have hsize := card_le_card (hsub.trans inter_subset_right)
      rw [Nat.card_Icc] at hsize
      omega
    have hnear := hsep t htA (mem_Ioc.mp htI).2 (mem_Ioc.mp htI).1
    have hm := fourth_plateau_offsets (t := t) (d := n / 6 - t) (D := 6 * (n / 6 - t))
      (n := n) (N := N) (B := B) (W := W) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) ha htA
    have hsplit := card_sdiff_add_card_inter (Icc t W) A
    rw [inter_comm, Nat.card_Icc] at hsplit
    omega
  · rw [not_nonempty_iff_eq_empty.mp hc, card_empty]
    omega

set_option maxRecDepth 4096 in
/-- The two edges charge disjoint ranges of empty complementary pairs.
Only one extra site remains after adding their contributions. -/
theorem fourth_plateau_high {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 24 ≤ n) (hl : n / 5 ≤ N) (hu : 30 * N ≤ 7 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 18 * (Ioc (n / 6) (n / 5) \ A).card ≤ n) :
    A.card ≤ n / 2 - N + n / 30 + 1 := by
  let u := n / 6
  let V := n / 5
  let H := (Ioc u V \ A).card
  let B := 5 * (5 * (H + 5) + 2)
  let W := (u + V) / 2
  have hb : 1 ≤ B := by unfold B; omega
  have hwidth : 100000 * B ≤ n := by unfold B H u V; omega
  have hedge : ∀ x ∈ A, x ≤ N → x ≤ B ∨ (u < x + B ∧ x ≤ V + B) :=
    fourth_plateau_edges hd hn hu ha hh
  clear hn hh
  have hsmall : 20 * B ≤ n / 60 := by
    rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right B (by decide : 60 * 20 ≤ 100000)).trans hwidth
  have hroom : W + 20 * B ≤ V := by
    apply (Nat.add_le_add_left hsmall W).trans
    unfold W V u
    omega
  have hcut : W ≤ N := by unfold W V u; omega
  have hsep (y : ℕ) (hy : y ∈ A) (hyW : y ≤ W) (hyB : B < y) : u < y + B :=
    ((hedge y hy (hyW.trans hcut)).resolve_left hyB.not_ge).1
  let E := A ∩ Icc 1 B
  let C := A ∩ Ioc B W
  let T := A ∩ Ioc W (V + B)
  have hprefix : A ∩ Icc 1 N ⊆ (E ∪ C) ∪ T := by
    intro y hy
    obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
    obtain ⟨hy1, hyN⟩ := mem_Icc.mp hyI
    rcases le_or_gt y B with hs | hs
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hyA, mem_Icc.mpr ⟨hy1, hs⟩⟩))
    rcases le_or_gt y W with h | h
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hyA, mem_Ioc.mpr ⟨hs, h⟩⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hyA, mem_Ioc.mpr
        ⟨h, ((hedge y hyA hyN).resolve_left hs.not_ge).2⟩⟩)
  have hcount := (card_le_card hprefix).trans (card_union_le _ _)
  have hcount' := card_union_le E C
  let empty := fun y => y ∉ A ∧ n - y ∉ A
  let I := Icc (2 * V - 10 * B) (2 * V + 10 * B)
  let L := (Ioc N (n / 2) \ I).filter empty
  let R := I.filter empty
  have hdis : Disjoint L R := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hy').1
  have hsub : L ∪ R ⊆ (Ioc N (n / 2)).filter empty := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨hyI, hempty⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_sdiff.mp hyI).1, hempty⟩
    · obtain ⟨hyI, hempty⟩ := mem_filter.mp hy
      have hbounds : 2 * (n / 5) - 10 * B ≤ y ∧ y ≤ 2 * (n / 5) + 10 * B :=
        mem_Icc.mp hyI
      have hmid : 2 * (n / 5) - n / 60 ≤ y ∧ y ≤ 2 * (n / 5) + n / 60 := by omega
      clear * - hmid hu hd hempty hb hwidth
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hempty⟩
  have hsum := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hsum
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have hmiddle : C.card ≤ W - u + 1 + L.card :=
    fourth_plateau_high_middle hd hwidth hu rfl ha hsep
  have htop : E.card + T.card ≤ V - W + R.card :=
    fourth_plateau_high_top (V := V) (B := B) (W := W) (E := E) (T := T)
      (by unfold V; omega) hb (by unfold W V u; omega) hroom ha
      inter_subset_left inter_subset_right inter_subset_left inter_subset_right
  unfold empty at hsum
  unfold W V u at hmiddle htop
  omega

end Erdos361.Reciprocal
