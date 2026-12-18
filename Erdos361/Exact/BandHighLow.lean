module

public import Erdos361.Exact.CriticalSeparation

/-!
# Charging the top of the prefix to empty pairs

Shift every chosen term between N - x and v by x. Its image has an
absent partner. The images that are themselves chosen lie below v,
so their count cancels against the chosen terms above N.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Above the prefix, k - 1 distinct prefix terms complete the
complement of any term sufficiently far inside the gap. -/
theorem band_high_gap {A : Finset ℕ} {n k N u z H B : ℕ}
    (hk : 3 ≤ k) (hn : (k + 1) * u ≤ n) (hz : n = k * N + z)
    (ha : Avoids A n) (hH : H = N - u - (A ∩ Finset.Ioc u N).card)
    (hB : B = k * (k * (H + k) + 2)) (W : ℕ) (hW : W + 2 * B ≤ 2 * u) :
    ∀ y ∈ Finset.Ico (N + z + B) W, y ∉ A := by
  intro y hy hyA
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hy
  have hwidth : (k - 1) * ((k - 1) * (H + (k - 1))) ≤ B := by
    rw [hB]
    exact Nat.mul_le_mul (by omega)
      ((Nat.mul_le_mul (by omega : k - 1 ≤ k) (by omega : H + (k - 1) ≤ H + k)).trans
        (Nat.le_add_right _ _))
  have hn' : (k - 1) * u + 2 * u ≤ n := by
    rwa [← Nat.add_mul, show k - 1 + 2 = k + 1 by omega]
  have hleft : (k - 1) * (u + H + (k - 1)) ≤ n - y := by
    have := Nat.le_mul_of_pos_left ((k - 1) * (H + (k - 1))) (by omega : 0 < k - 1)
    rw [Nat.add_assoc, Nat.mul_add]
    omega
  have hle : y ≤ n := by omega
  have hright : n - y + (k - 1) * ((k - 1) * (H + (k - 1))) ≤ (k - 1) * N := by
    have hz' : n = (k - 1) * N + N + z := by
      rw [← Nat.succ_mul, show (k - 1).succ = k by omega, hz]
    omega
  obtain ⟨S, hS, _, hsum⟩ := exists_dense_interval_sum (by omega : 2 ≤ k - 1) hH hleft hright
  have hyS : y ∉ S := by
    intro h
    have := (Finset.mem_Ioc.mp (Finset.mem_inter.mp (hS h)).2).2
    have : 0 < B := by rw [hB]; exact Nat.mul_pos (by omega) (by omega)
    omega
  apply ha (insert y S) (Finset.mem_powerset.mpr
    (Finset.insert_subset hyA (hS.trans Finset.inter_subset_left)))
  rw [Finset.sum_insert hyS, hsum, Nat.add_sub_of_le hle]

/-- A gap of width x above the prefix ensures that every chosen term
in its final x sites costs a distinct empty complementary pair. -/
theorem band_high_low {A : Finset ℕ} {n N x v W h : ℕ}
    (heven : n = 2 * h) (hx : x = 0 ∨ x ∈ A) (hsmall : 2 * x ≤ N)
    (hv : N < v) (hW : v + x ≤ W) (hh : W ≤ h) (ha : Avoids A n)
    (hgap : ∀ y ∈ Finset.Ico v W, y ∉ A) :
    (A ∩ Finset.Ioc (N - x) N).card ≤
      ((Finset.Ioo N W).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  rcases hx with rfl | hx
  · simp
  let T := A ∩ Finset.Ioc (N - x) N
  let C := A ∩ Finset.Ioo N v
  let H := (Finset.Ioo N W).filter (fun y => y ∉ A ∧ n - y ∉ A)
  have hd : Disjoint T C := by
    refine Finset.disjoint_left.mpr fun y hy hy' => ?_
    exact (Finset.mem_Ioo.mp (Finset.mem_inter.mp hy').2).1.not_ge
      (Finset.mem_Ioc.mp (Finset.mem_inter.mp hy).2).2
  have hmaps : Set.MapsTo (· + x) (T ∪ C : Finset ℕ) (H ∪ C : Finset ℕ) := by
    intro y hy
    have hb : y ∈ A ∧ N - x < y ∧ y < v := by
      rcases Finset.mem_union.mp hy with h | h
      · obtain ⟨hyA, hyI⟩ := Finset.mem_inter.mp h
        obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hyI
        exact ⟨hyA, hl, hr.trans_lt hv⟩
      · obtain ⟨hyA, hyI⟩ := Finset.mem_inter.mp h
        obtain ⟨hl, hr⟩ := Finset.mem_Ioo.mp hyI
        exact ⟨hyA, by omega, hr⟩
    obtain ⟨hyA, hl, hr⟩ := hb
    change y + x ∈ H ∪ C
    by_cases hyx : y + x ∈ A
    · apply Finset.mem_union_right
      refine Finset.mem_inter.mpr ⟨hyx, Finset.mem_Ioo.mpr ⟨by omega, ?_⟩⟩
      exact lt_of_not_ge fun h => hgap _ (Finset.mem_Ico.mpr ⟨h, by omega⟩) hyx
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hyx, ?_⟩
      intro hz
      apply ha (insert x {y, n - (y + x)}) (Finset.mem_powerset.mpr
        (Finset.insert_subset hx (Finset.insert_subset hyA (Finset.singleton_subset_iff.mpr hz))))
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_pair (by omega : y ≠ n - (y + x))]
      omega
  have hbound := Finset.card_le_card_of_injOn (· + x) hmaps
    (fun _ _ _ _ he => Nat.add_right_cancel he)
  rw [Finset.card_union_of_disjoint hd] at hbound
  exact Nat.le_of_add_le_add_right (hbound.trans (Finset.card_union_le H C))

end Erdos361.Reciprocal
