module

public import Erdos361.Exact.FifthPlateauGap
import Erdos361.Exact.BandCountMiddle
import Erdos361.Exact.FifthPlateauHighMiddle
import Erdos361.Exact.FifthPlateauHighTop
import Erdos361.Exact.OuterPairs

/-! # The complementary order-six plateau on the fifth band -/

@[expose] public section

namespace Erdos361.Reciprocal

set_option maxRecDepth 4096 in
/-- The two edges of the dense interval charge disjoint ranges of
empty complementary pairs. Their charges leave a single extra site. -/
theorem fifth_plateau_upper_high {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hn : 100000000 ≤ n) (_hl : n / 6 ≤ N) (hu : 5 * N ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hholes : 100000000 * ((Finset.Ioc (n / 7) (n / 6) \ A).card + 1) ≤ n) :
    A.card ≤ n / 2 - N + n / 42 + 1 := by
  let u := n / 7
  let V := n / 6
  let H := (Finset.Ioc u V \ A).card
  let B := 6 * (6 * (H + 6) + 2)
  let W := (u + V) / 2
  have hsmall : 100000000 * (H + 1) ≤ n := hholes
  have hb : 1 ≤ B := by unfold B; omega
  have hwidth : 100000 * B ≤ n := by unfold B; omega
  have hroom : W + 20 * B ≤ V := by
    have hle : 1680 * B ≤ n :=
      (Nat.mul_le_mul_right B (by decide : 1680 ≤ 100000)).trans hwidth
    have hle' : 20 * B ≤ n / 84 := by
      rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm, ← Nat.mul_assoc]
      exact hle
    apply (Nat.add_le_add_left hle' W).trans
    unfold W V u
    omega
  have hgap := fifth_plateau_gap (H := H) (B := B) (W := N + 1) hd ha rfl rfl (by omega)
  have hH : H = V - u - (A ∩ Finset.Ioc u V).card := by
    have hcount := Finset.card_sdiff_add_card_inter (Finset.Ioc u V) A
    rw [Nat.card_Ioc, Finset.inter_comm] at hcount
    unfold H
    omega
  have hsep (y : ℕ) (hy : y ∈ A) (hyB : B < y) : u < y + B := by
    exact band_no_intermediate (z := 0) (by decide : 2 ≤ 6) (by unfold u; omega)
      (by unfold V; omega) ha hy hH rfl (by omega)
  let E := A ∩ Finset.Icc 1 B
  let C := A ∩ Finset.Ioc B W
  let T := A ∩ Finset.Ioc W (V + B)
  have hprefix : A ∩ Finset.Icc 1 N ⊆ (E ∪ C) ∪ T := by
    intro y hy
    obtain ⟨hyA, hyI⟩ := Finset.mem_inter.mp hy
    obtain ⟨hy1, hyN⟩ := Finset.mem_Icc.mp hyI
    rcases le_or_gt y W with h | h
    · apply Finset.mem_union_left
      rcases le_or_gt y B with hs | hs
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyA, Finset.mem_Icc.mpr ⟨hy1, hs⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyA, Finset.mem_Ioc.mpr ⟨hs, h⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyA,
        Finset.mem_Ioc.mpr ⟨h, le_of_not_gt (fun h' =>
          hgap y (Finset.mem_Ico.mpr ⟨h'.le, Nat.lt_succ_of_le hyN⟩) hyA)⟩⟩)
  have hcount := (Finset.card_le_card hprefix).trans (Finset.card_union_le _ _)
  have hcount' := Finset.card_union_le E C
  let empty := fun y => y ∉ A ∧ n - y ∉ A
  let L := (Finset.Ioo N (n / 2 - 8 * B)).filter empty
  let R := (Finset.Icc (n / 2 - 8 * B) (n / 2)).filter empty
  have hdis : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun y hy hy' => ?_
    exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp hy).1).2.not_ge
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hy').1).1
  have hsub : L ∪ R ⊆ (Finset.Ioc N (n / 2)).filter empty := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨hyI, hempty⟩ := Finset.mem_filter.mp hy
      have := Finset.mem_Ioo.mp hyI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨this.1, by omega⟩, hempty⟩
    · obtain ⟨hyI, hempty⟩ := Finset.mem_filter.mp hy
      have := Finset.mem_Icc.mp hyI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, this.2⟩, hempty⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hh
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have hmiddle : C.card ≤ W - u + 1 + L.card :=
    fifth_plateau_high_middle hd hb hwidth hu rfl ha hsep
  have htop : E.card + T.card ≤ V - W + R.card :=
    fifth_plateau_high_top (V := V) (B := B) (W := W) (E := E) (T := T)
      (by unfold V; omega) hb (by unfold W V u; omega) hroom ha
      Finset.inter_subset_left Finset.inter_subset_right
      Finset.inter_subset_left Finset.inter_subset_right
  unfold empty at hh
  unfold W V u at hmiddle htop
  omega

end Erdos361.Reciprocal
