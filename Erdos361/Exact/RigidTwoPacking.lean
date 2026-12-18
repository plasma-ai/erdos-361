module

public import Erdos361.UpperBound.SemigroupReduction
public import Erdos361.UpperBound.Outer.Counting

/-!
# Finite packing in two residue classes

The omitted multiple obtained by subtracting copies of the first
nonmultiple bounds the number of multiples in a prefix. Counting the
holes in the other class as occupied retains the slack in both bounds.
-/

@[expose] public section

open scoped Classical

namespace Erdos361.Reciprocal

/-- If some multiple above the endpoint is missing, the first such
omission bounds the proportion of multiples by one half. -/
private theorem half_multiples_of_later_omission {S : AddSubmonoid ℕ} {N d y : ℕ}
    (hd : 0 < d) (hdy : d ∣ y) (hy : N < y) (hmiss : y ∉ S) :
    2 * ((Finset.Icc 1 N).filter fun w => w ∈ S ∧ d ∣ w).card ≤ N / d := by
  let W := (Finset.Icc 1 N).filter fun w => w ∈ S ∧ d ∣ w
  have hex : ∃ j, N < d * j ∧ d * j ∉ S :=
    ⟨y / d, by rw [Nat.mul_div_cancel' hdy]; exact ⟨hy, hmiss⟩⟩
  let j := Nat.find hex
  obtain ⟨hj, hjS⟩ : N < d * j ∧ d * j ∉ S := Nat.find_spec hex
  let P := (Finset.Ioo 0 (d * j)).filter fun w => w ∈ S ∧ d ∣ w
  have hP : 2 * P.card ≤ d * j / d - 1 :=
    two_mul_card_le_of_notMem hd (dvd_mul_right d j) hjS
  rw [Nat.mul_div_cancel_left _ hd] at hP
  -- Charge every intervening multiple against the bound at d * j.
  let Q := (Finset.Ioo (N / d) j).image (d * ·)
  have hQ : Q.card = j - N / d - 1 := by
    rw [Finset.card_image_of_injective _ fun a b hab => Nat.eq_of_mul_eq_mul_left hd hab,
      Nat.card_Ioo]
  have hdisj : Disjoint W Q := by
    rw [Finset.disjoint_left]
    intro w hw hwQ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hwQ
    have hNi := (Nat.div_lt_iff_lt_mul hd).mp (Finset.mem_Ioo.mp hi).1
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).2
    rw [Nat.mul_comm] at hNi
    omega
  have hsub : W ∪ Q ⊆ P := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨hwI, hrest⟩ := Finset.mem_filter.mp hw
      have := Finset.mem_Icc.mp hwI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr (by omega), hrest⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hNi, hij⟩ := Finset.mem_Ioo.mp hi
      rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm] at hNi
      have hiS : d * i ∈ S := by
        by_contra h
        exact Nat.find_min hex hij ⟨hNi, h⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,
        Nat.mul_lt_mul_of_pos_left hij hd⟩, hiS, dvd_mul_right d i⟩
  have hj' : N / d < j := by
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm]
    exact hj
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hQ] at hcount
  change 2 * W.card ≤ N / d
  generalize N / d = q at hcount hj' ⊢
  omega

/-- Multiples through the smaller of the omission and the endpoint
occupy at most half of the available sites. -/
private theorem half_multiples_prefix {S : AddSubmonoid ℕ} {N d y : ℕ}
    (hd : 0 < d) (hdy : d ∣ y) (hmiss : y = 0 ∨ y ∉ S) :
    2 * d * ((Finset.Icc 1 (min y N)).filter fun w => w ∈ S ∧ d ∣ w).card ≤ min y N := by
  rw [mul_comm 2 d, mul_assoc, mul_comm d]
  apply (Nat.le_div_iff_mul_le hd).mp
  rcases le_or_gt y N with hy | hy
  · rw [min_eq_left hy]
    rcases hmiss with rfl | hmiss
    · simp
    have hsub : ((Finset.Icc 1 y).filter fun w => w ∈ S ∧ d ∣ w) ⊆
        (Finset.Ioo 0 y).filter fun w => w ∈ S ∧ d ∣ w := by
      intro w hw
      obtain ⟨hwI, hwS, hdw⟩ := Finset.mem_filter.mp hw
      have := Finset.mem_Icc.mp hwI
      have hne : w ≠ y := fun h => hmiss (h ▸ hwS)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr (by omega), hwS, hdw⟩
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans
      ((two_mul_card_le_of_notMem hd hdy hmiss).trans (Nat.sub_le _ _))
  · rw [min_eq_right hy.le]
    exact half_multiples_of_later_omission hd hdy hy (hmiss.resolve_left (by omega))

/-- The two-class estimates retain both the number of holes in the
second class and the contribution of the initial multiples. -/
theorem rigid_two_packing {S : AddSubmonoid ℕ} {n N d X h : ℕ} (hn : n ∉ S) (hd : 0 < d)
    (hXS : X ∈ S) (_hX0 : 0 < X) (hXE : X ≤ N)
    (hclass : ∀ m ∈ S, 0 < m → m ≤ N → ¬ d ∣ m → X ≤ m ∧ m ≡ X [MOD d])
    (hhX : h * X ≡ n [MOD d]) :
    let y := n - h * X
    let W := (Finset.Icc 1 (min y N)).filter (fun w => w ∈ S ∧ d ∣ w)
    let H := (Finset.Icc X N).filter (fun w => w ≡ X [MOD d] ∧ w ∉ S)
    let m := semigroupPrefixCard S N
    2 * d * (m + H.card) + 2 * X + min y N ≤ 4 * N + 2 * d ∧
      d * (m + H.card) + X + min y N ≤ 2 * N + d + d * W.card := by
  intro y W H m
  have hdy : d ∣ y := by
    rcases le_total (h * X) n with hle | hge
    · exact (Nat.modEq_iff_dvd' hle).mp hhX
    · rw [show y = 0 from Nat.sub_eq_zero_of_le hge]
      exact dvd_zero d
  have hmiss : y = 0 ∨ y ∉ S := by
    rcases le_total n (h * X) with hy | hy
    · exact Or.inl (Nat.sub_eq_zero_of_le hy)
    right
    intro hyS
    have hhXS : h * X ∈ S := by simpa [smul_eq_mul] using S.nsmul_mem hXS h
    have hsum := S.add_mem hyS hhXS
    rw [show y + h * X = n from Nat.sub_add_cancel hy] at hsum
    exact hn hsum
  have hW : 2 * d * W.card ≤ min y N := half_multiples_prefix hd hdy hmiss
  let T := (Finset.Ioc (min y N) N).filter (fun w => d ∣ w)
  have hT : d * T.card + min y N ≤ N := by
    rcases le_total y N with hy | hy
    · have hpack : T.card ≤ (N - y) / d := by
        apply card_le_div hd
        intro w hw
        obtain ⟨hwI, hdw⟩ := Finset.mem_filter.mp hw
        rw [min_eq_left hy] at hwI
        obtain ⟨hyw, hwN⟩ := Finset.mem_Ioc.mp hwI
        exact ⟨hyw, hwN, ((Nat.modEq_iff_dvd' hyw.le).mpr (Nat.dvd_sub hdw hdy)).symm⟩
      rw [min_eq_left hy, Nat.mul_comm]
      have := (Nat.le_div_iff_mul_le hd).mp hpack
      omega
    · simp [T, min_eq_right hy]
  let V := (Finset.Icc X N).filter (fun w => w ≡ X [MOD d])
  have hV : d * V.card + X ≤ N + d := by
    have hpack : V.card ≤ (N - X) / d + 1 := by
      apply card_le_div_add_one
      intro w hw
      obtain ⟨hwI, hwmod⟩ := Finset.mem_filter.mp hw
      exact ⟨(Finset.mem_Icc.mp hwI).1, (Finset.mem_Icc.mp hwI).2, hwmod⟩
    have hmul := Nat.mul_le_mul_left d hpack
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have := Nat.mul_div_le (N - X) d
    omega
  let A := (Finset.Icc 1 N).filter (· ∈ S)
  have hdisj : Disjoint A H := by
    rw [Finset.disjoint_left]
    exact fun _ hw hwH => (Finset.mem_filter.mp hwH).2.2 (Finset.mem_filter.mp hw).2
  have hsub : A ∪ H ⊆ W ∪ T ∪ V := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨hwI, hwS⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw0, hwN⟩ := Finset.mem_Icc.mp hwI
      by_cases hdw : d ∣ w
      · apply Finset.mem_union_left
        rcases le_or_gt w (min y N) with hw | hw
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw0, hw⟩, hwS, hdw⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hw, hwN⟩, hdw⟩)
      · obtain ⟨hXw, hwmod⟩ := hclass w hwS hw0 hwN hdw
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hXw, hwN⟩, hwmod⟩)
    · obtain ⟨hwI, hwmod, -⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwI, hwmod⟩)
  have hcount : m + H.card ≤ W.card + T.card + V.card := by
    change A.card + H.card ≤ _
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hscaled := Nat.mul_le_mul_left d hcount
  rw [Nat.mul_add d (W.card + T.card), Nat.mul_add d W.card] at hscaled
  rw [mul_assoc 2 d] at hW ⊢
  constructor <;> omega

end Erdos361.Reciprocal
