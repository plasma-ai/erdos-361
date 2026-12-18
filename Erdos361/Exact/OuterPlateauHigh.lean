module

public import Erdos361.Exact.OuterPlateauHighEdges
import Erdos361.Exact.OuterPlateauHighLow
import Erdos361.Exact.OuterPlateauHighTop
import Erdos361.Exact.OuterPairs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Max

/-!
# Local upper bound for the complementary outer plateau

Charge missing complementary pairs near multiples of U to the
left edge. The remaining pairs cover the low terms and the right
edge since each of those bounds uses twice the excess.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Middle terms above the small initial interval, through the
midpoint of the dense band. -/
private theorem outer_high_middle {m n N U D W T : ℕ} {A : Finset ℕ}
    (hm : 7 ≤ m) (hn : n = (m + 1) * U) (hu : U = m * D)
    (heven : n = 2 * (n / 2)) (hT : 2 * ((m + 1) * T) < D)
    (hN : N + 2 * T ≤ 2 * U) (hW : W = U + D / 2) (ha : Avoids A n)
    (hsep : ∀ y ∈ A, y ≤ W → T < y → U ≤ y + T) :
    (A ∩ Ioc T W).card ≤ W - U + 1 +
      ((Ioc N (n / 2)).filter fun y =>
        ¬ (D ≤ y % U ∧ y % U + D ≤ U) ∧ y ∉ A ∧ n - y ∉ A).card := by
  let C := A ∩ Ioc T W
  change C.card ≤ _
  by_cases hc : C.Nonempty
  · let t := C.min' hc
    obtain ⟨htA, htI⟩ := mem_inter.mp (min'_mem C hc)
    have hmin : ∀ y ∈ C, t ≤ y := fun _ hy => min'_le _ _ hy
    have hsub : C ⊆ A ∩ Icc t W := fun y hy => mem_inter.mpr
      ⟨(mem_inter.mp hy).1, mem_Icc.mpr
        ⟨hmin y hy, (mem_Ioc.mp (mem_inter.mp hy).2).2⟩⟩
    rcases le_or_gt U t with ht | ht
    · have hsize := card_le_card (hsub.trans inter_subset_right)
      rw [Nat.card_Icc] at hsize
      omega
    have hnear : U ≤ t + T := hsep t htA (mem_Ioc.mp htI).2 (mem_Ioc.mp htI).1
    have hd := Nat.mul_le_mul_left (m + 1) (show U - t ≤ T by omega)
    have hleft := outer_plateau_high_left (t := t) (d := U - t) (N := N) (W := W)
      hm hn hu heven (by omega) (by omega) (by omega) (by omega) ha htA
    have hsplit := card_sdiff_add_card_inter (Icc t W) A
    rw [inter_comm, Nat.card_Icc] at hsplit
    have hcount := card_le_card hsub
    omega
  · rw [not_nonempty_iff_eq_empty.mp hc, card_empty]
    omega

/-- The upper edge charges two pairs per excess site, allowing the
same pairs to pay for the initial interval as well. -/
private theorem outer_high_right {m n N U V D W T : ℕ} {A : Finset ℕ}
    (hm : 7 ≤ m) (hn : n = m * V) (hu : U = m * D) (hv : V = U + D)
    (heven : n = 2 * (n / 2)) (hT : 2 * ((m + 1) * T) < D)
    (hl : V ≤ N) (hr : N ≤ U + V / 2) (hW : W = U + D / 2) (ha : Avoids A n)
    (hsep : ∀ y ∈ A, y ≤ N → y ≤ V + T) :
    2 * (A ∩ Ioc W N).card ≤ 2 * (V - W) +
      ((Ioc N (n / 2)).filter fun y =>
        (D ≤ y % U ∧ y % U + D ≤ U) ∧ y ∉ A ∧ n - y ∉ A).card := by
  let C := A ∩ Ioc W N
  change 2 * C.card ≤ _
  by_cases hc : C.Nonempty
  · let t := C.max' hc
    obtain ⟨htA, htI⟩ := mem_inter.mp (max'_mem C hc)
    have hmax : ∀ y ∈ C, y ≤ t := fun _ hy => le_max' _ _ hy
    have hsub : C ⊆ A ∩ Ioc W t := fun y hy => mem_inter.mpr
      ⟨(mem_inter.mp hy).1, mem_Ioc.mpr
        ⟨(mem_Ioc.mp (mem_inter.mp hy).2).1, hmax y hy⟩⟩
    rcases le_or_gt t V with ht | ht
    · have hsize := card_le_card (hsub.trans inter_subset_right)
      rw [Nat.card_Ioc] at hsize
      omega
    have hnear : t ≤ V + T := hsep t htA (mem_Ioc.mp htI).2
    have hb := Nat.mul_le_mul (Nat.le_succ m) (show t - V ≤ T by omega)
    change m * (t - V) ≤ (m + 1) * T at hb
    have hnt : n + m * (t - V) = m * t := by
      rw [hn, ← Nat.mul_add, Nat.add_sub_of_le ht.le]
    have hright := outer_plateau_high_top (N := N) (W := W) hm hnt heven
      (by omega) (by omega) ha htA (fun y => D ≤ y % U ∧ y % U + D ≤ U)
      (fun _ hlo hhi hrem => outer_plateau_right_mod hn hu hv hm (by omega : t = V + (t - V))
        (by omega) (hl.trans_lt hlo) hhi hrem)
    have hsplit := card_sdiff_add_card_inter (Ioc W t) A
    rw [inter_comm, Nat.card_Ioc] at hsplit
    have hcount := card_le_card hsub
    omega
  · rw [not_nonempty_iff_eq_empty.mp hc, card_empty]
    omega

/-- The initial terms force two disjoint families of empty pairs. -/
private theorem outer_high_initial {m n N U V D T : ℕ} {A : Finset ℕ}
    (hm : 7 ≤ m) (hn : n = m * (m + 1) * D) (hu : U = m * D) (hv : V = (m + 1) * D)
    (hr : N ≤ U + V / 2) (ha : Avoids A n) (hT : 1000 * (m + 1) * T ≤ D)
    (hH : m * (m * ((Ioc U V \ A).card + m)) ≤ T) :
    2 * (A ∩ Icc 1 T).card ≤
      ((Ioc N (n / 2)).filter fun y =>
        (D ≤ y % U ∧ y % U + D ≤ U) ∧ y ∉ A ∧ n - y ∉ A).card := by
  let E := A ∩ Icc 1 T
  change 2 * E.card ≤ _
  by_cases he : E.Nonempty
  · let x := E.max' he
    obtain ⟨hxA, hxI⟩ := mem_inter.mp (max'_mem E he)
    have hsub : E ⊆ Icc 1 x := fun _ hy =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_inter.mp hy).2).1, le_max' _ _ hy⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (Nat.mul_le_mul_left 2 hcard).trans
      (outer_plateau_high_low hm hn hu hv hr ha hT hH hxA (mem_Icc.mp hxI).1 (mem_Icc.mp hxI).2)
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
    omega

/-- The complementary plateau bound on every multiple of m(m+1),
given density on the band and localization of the prefix. -/
theorem outer_plateau_high {m n U V D N T : ℕ} {A : Finset ℕ}
    (hm : 7 ≤ m) (hn : n = m * (m + 1) * D) (hu : U = m * D) (hv : V = (m + 1) * D)
    (hl : V ≤ N) (hr : N ≤ U + V / 2) (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hT : 1000 * (m + 1) * T ≤ D) (hH : m * (m * ((Ioc U V \ A).card + m)) ≤ T)
    (he : ∀ y ∈ A, y ≤ N → y ≤ T ∨ (U ≤ y + T ∧ y ≤ V + T)) :
    A.card ≤ n / 2 - N + (V - U) + 1 := by
  have heven : n = 2 * (n / 2) := by
    obtain ⟨j, hj⟩ := Nat.even_mul_succ_self m
    change m * (m + 1) = j + j at hj
    rw [hj, Nat.add_mul] at hn
    omega
  have hnU : n = (m + 1) * U := by rw [hn, hu, Nat.mul_comm m (m + 1), Nat.mul_assoc]
  have hnV : n = m * V := by rw [hn, hv, Nat.mul_assoc]
  have hVU : V = U + D := by rw [hv, hu, Nat.succ_mul]
  have hscale := Nat.mul_le_mul_right D hm
  have hsize := Nat.mul_le_mul_right V hm
  have hpos : 0 < T := by
    refine lt_of_lt_of_le ?_ hH
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hsmall : 2 * ((m + 1) * T) < D := by
    rw [Nat.mul_assoc] at hT
    have : T ≤ (m + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos _)
    omega
  have hT' : T ≤ (m + 1) * T := Nat.le_mul_of_pos_left T (Nat.succ_pos _)
  let W := U + D / 2
  have hcut : W ≤ N := by unfold W; omega
  have hprefix : A ∩ Icc 1 N ⊆ ((A ∩ Icc 1 T) ∪ (A ∩ Ioc T W)) ∪ (A ∩ Ioc W N) := by
    intro y hy
    obtain ⟨hyA, hyI⟩ := mem_inter.mp hy
    obtain ⟨hy1, hyN⟩ := mem_Icc.mp hyI
    rcases le_or_gt y T with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hyA, mem_Icc.mpr ⟨hy1, h⟩⟩))
    rcases le_or_gt y W with h' | h'
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hyA, mem_Ioc.mpr ⟨h, h'⟩⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hyA, mem_Ioc.mpr ⟨h', hyN⟩⟩)
  have hcount := (card_le_card hprefix).trans (card_union_le _ _)
  have hcount' := card_union_le (A ∩ Icc 1 T) (A ∩ Ioc T W)
  let L := (Ioc N (n / 2)).filter fun y =>
    ¬ (D ≤ y % U ∧ y % U + D ≤ U) ∧ y ∉ A ∧ n - y ∉ A
  let R := (Ioc N (n / 2)).filter fun y =>
    (D ≤ y % U ∧ y % U + D ≤ U) ∧ y ∉ A ∧ n - y ∉ A
  have hdis : Disjoint L R := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    exact (mem_filter.mp hy).2.1 (mem_filter.mp hy').2.1
  have hsub : L ∪ R ⊆ (Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
    intro y hy
    rcases mem_union.mp hy with hy | hy <;>
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.2⟩
  have hsum := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hsum
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have hmiddle : (A ∩ Ioc T W).card ≤ W - U + 1 + L.card :=
    outer_high_middle hm hnU hu heven hsmall (by omega) rfl ha
      (fun y hy hyW hyt => ((he y hy (hyW.trans hcut)).resolve_left hyt.not_ge).1)
  have hright : 2 * (A ∩ Ioc W N).card ≤ 2 * (V - W) + R.card :=
    outer_high_right hm hnV hu hVU heven hsmall hl hr rfl ha (by
      intro y hy hyN
      rcases he y hy hyN with h | h
      · omega
      · exact h.2)
  have hlow : 2 * (A ∩ Icc 1 T).card ≤ R.card :=
    outer_high_initial hm hn hu hv hr ha hT hH
  have hW : U ≤ W ∧ W ≤ V := by unfold W; omega
  omega

end Erdos361.Reciprocal
