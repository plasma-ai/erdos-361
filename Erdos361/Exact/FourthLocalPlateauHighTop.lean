module

public import Erdos361.Exact.BandHighMiddleChain
import Erdos361.Exact.RestrictedSum
import Mathlib.Data.Finset.Max

/-!
# Empty complementary pairs around 2n / 5

Two and three reflected upper terms exclude the two sides of a pair.
When the exclusion ranges do not meet, shift by the largest low term.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A low sum and two or three upper terms forbid the complementary term. -/
private theorem fourth_high_exclude {n V B W e m y j : ℕ} {A S T : Finset ℕ}
    (hn : n = 5 * V) (hb : 1 ≤ B) (hw : B ≤ W) (hwidth : W + 20 * B ≤ V)
    (ha : Avoids A n) (hS : S ⊆ A) (hs : S ⊆ Finset.Icc 1 B)
    (hT : T ⊆ A) (ht : T ⊆ Finset.Ioc W (V + B))
    (he : e ≤ B) (hm : V + m = e + T.card + W) (hz : (∑ x ∈ S, x) ≤ B)
    (hj : j = 2 ∨ j = 3) (hlo : j * V ≤ y + 10 * B)
    (hy : y + j * e + j * (j - 1) / 2 ≤ j * V + j * m + ∑ x ∈ S, x) :
    n - y ∉ A := by
  let f (x : ℕ) := V + B + 1 - x
  have hinj : (T : Set ℕ).InjOn f := by
    intro x hx y hy hxy
    have hx' := Finset.mem_Ioc.mp (ht hx)
    have hy' := Finset.mem_Ioc.mp (ht hy)
    unfold f at hxy
    omega
  have hsub : T.image f ⊆ Finset.Icc 1 (V + B - W) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Ioc.mp (ht hw)
    unfold f
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let s := j * (V + B + 1) + (∑ x ∈ S, x) - y
  have hc := Finset.card_image_of_injOn hinj
  have htcard := Finset.card_le_card ht
  rw [Nat.card_Ioc] at htcard
  have hl : j * (V + B - W - (T.image f).card) + j * (j + 1) / 2 ≤ s := by
    unfold s
    rcases hj with rfl | rfl <;> omega
  have hu : s ≤ V + B - W := by
    unfold s
    rcases hj with rfl | rfl <;> omega
  have hy' : V + B < n - y := by rcases hj with rfl | rfl <;> omega
  obtain ⟨R, hR, hcard, hsum⟩ := exists_restricted_sum hsub (by omega : 2 ≤ j)
    (by omega) hl (fun _ _ _ => by omega)
  obtain ⟨U, hU, rfl⟩ := Finset.subset_image_iff.mp hR
  have hinjU : (U : Set ℕ).InjOn f := hinj.mono hU
  rw [Finset.card_image_of_injOn hinjU] at hcard
  rw [Finset.sum_image hinjU] at hsum
  have heq : (∑ x ∈ U, x) + (∑ x ∈ U, f x) = j * (V + B + 1) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, (V + B + 1) := Finset.sum_congr rfl fun x hx => by
        have := Finset.mem_Ioc.mp (ht (hU hx))
        unfold f
        omega
      _ = j * (V + B + 1) := by rw [Finset.sum_const, smul_eq_mul, hcard]
  have hd : Disjoint S U := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have := Finset.mem_Ioc.mp (ht (hU hy))
    have := Finset.mem_Icc.mp (hs hx)
    omega
  have hdis : n - y ∉ S ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · have := Finset.mem_Icc.mp (hs h)
      omega
    · have := Finset.mem_Ioc.mp (ht (hU h))
      omega
  intro h
  apply ha (insert (n - y) (S ∪ U)) (Finset.mem_powerset.mpr
    (Finset.insert_subset h (Finset.union_subset hS (hU.trans hT))))
  rw [Finset.sum_insert hdis, Finset.sum_union hd]
  have hspos : 0 < s := by rcases hj with rfl | rfl <;> omega
  unfold s at hsum hspos
  omega

/-- Moving by a chosen low term across the interval forces at least
that many empty pairs when the two ends have opposite exclusions. -/
private theorem fourth_high_shift {n x l u : ℕ} {A : Finset ℕ}
    (ha : Avoids A n) (hx : x ∈ A) (hl : x < l) (hu : 2 * u < n)
    (hwidth : l + x ≤ u) (hleft : ∀ y, l ≤ y → y < l + x → n - y ∉ A)
    (hright : ∀ y, u < y + x → y ≤ u → y ∉ A) :
    x ≤ ((Finset.Icc l u).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let C := A ∩ Finset.Icc l u
  let F := (Finset.Icc l u).filter (fun y => y ∉ A ∧ n - y ∉ A)
  have hsub : Finset.Ico l (l + x) ∪ C.image (· + x) ⊆ F ∪ C := by
    intro y hy
    have hmem : y ∈ Finset.Icc l u ∧ n - y ∉ A := by
      rcases Finset.mem_union.mp hy with h | h
      · obtain ⟨hl', hu'⟩ := Finset.mem_Ico.mp h
        exact ⟨Finset.mem_Icc.mpr ⟨hl', by omega⟩, hleft y hl' hu'⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hzA, hzI⟩ := Finset.mem_inter.mp hz
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hzI
        have hle : z + x ≤ u := le_of_not_gt fun h => hright z h hhi hzA
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩,
          band_high_three ha hx hzA (by omega) (by omega) (by omega)⟩
    by_cases hyA : y ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyA, hmem.1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem.1, hyA, hmem.2⟩)
  have hd : Disjoint (Finset.Ico l (l + x)) (C.image (· + x)) := by
    refine Finset.disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy'
    have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hz).2).1
    exact (Finset.mem_Ico.mp hy).2.not_ge (Nat.add_le_add_right this _)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le F C)
  have hinj : Function.Injective (fun z : ℕ => z + x) := fun _ _ h => Nat.add_right_cancel h
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj, Nat.card_Ico] at hcard
  change x ≤ F.card
  omega

/-- The low terms and the terms above W cost at most V - W sites
plus empty complementary pairs within 10B of 2V. -/
theorem fourth_plateau_high_top {n V B W : ℕ} {A E T : Finset ℕ}
    (hn : n = 5 * V) (hb : 1 ≤ B) (hw : B ≤ W) (hwidth : W + 20 * B ≤ V)
    (ha : Avoids A n) (hE : E ⊆ A) (he : E ⊆ Finset.Icc 1 B)
    (hT : T ⊆ A) (ht : T ⊆ Finset.Ioc W (V + B)) :
    E.card + T.card ≤ V - W +
      ((Finset.Icc (2 * V - 10 * B) (2 * V + 10 * B)).filter
        (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  have hecard : E.card ≤ B := by simpa [Nat.card_Icc] using Finset.card_le_card he
  have htcard := Finset.card_le_card ht
  rw [Nat.card_Ioc] at htcard
  by_cases h : E.card + T.card ≤ V - W
  · omega
  let m := E.card + T.card - (V - W)
  have hm : V + m = E.card + T.card + W := by unfold m; omega
  have hmpos : 1 ≤ m := by omega
  have hmle : m ≤ 2 * B := by omega
  let F := (Finset.Icc (2 * V - 10 * B) (2 * V + 10 * B)).filter
    (fun y => y ∉ A ∧ n - y ∉ A)
  suffices m ≤ F.card by change _ ≤ V - W + F.card; omega
  obtain ⟨S, hs, hsize, htop, hx⟩ :
      ∃ S ⊆ E, E.card ≤ (∑ x ∈ S, x) ∧ (∑ x ∈ S, x) ≤ B ∧
        (0 < E.card → (∑ x ∈ S, x) ∈ A) := by
    by_cases hpos : E.Nonempty
    · let x := E.max' hpos
      have hx : x ∈ E := Finset.max'_mem _ _
      have hsub : E ⊆ Finset.Icc 1 x := fun y hy =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (he hy)).1, Finset.le_max' _ y hy⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, ?_⟩
      simp only [Finset.sum_singleton]
      exact ⟨by omega, (Finset.mem_Icc.mp (he hx)).2, fun _ => hE hx⟩
    · exact ⟨∅, Finset.empty_subset _, by simp [Finset.not_nonempty_iff_eq_empty.mp hpos]⟩
  have hmiss {y j : ℕ} := fourth_high_exclude (y := y) (j := j) hn hb hw hwidth ha
    (hs.trans hE) (hs.trans he) hT ht hecard hm htop
  rcases le_or_gt m E.card with hle | hgt
  · apply le_trans (hle.trans hsize)
    apply fourth_high_shift (l := 2 * V - 10 * B) (u := 2 * V + 10 * B) ha
      (hx (by omega)) (by omega) (by omega) (by omega)
    · intro y hl hu
      exact hmiss (j := 2) (Or.inl rfl) (by omega) (by omega)
    · intro y hl hu
      have := hmiss (y := n - y) (j := 3) (Or.inr rfl) (by omega) (by omega)
      rwa [Nat.sub_sub_self (show y ≤ n by omega)] at this
  · have hsub : Finset.Ico (2 * V) (2 * V + m) ⊆ F := by
      intro y hy
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · have := hmiss (y := n - y) (j := 3) (Or.inr rfl) (by omega) (by omega)
        rwa [Nat.sub_sub_self (show y ≤ n by omega)] at this
      · exact hmiss (j := 2) (Or.inl rfl) (by omega) (by omega)
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    omega

end Erdos361.Reciprocal
