module

public import Erdos361.Exact.FifthThirteenEdgeSites
import Erdos361.Exact.CriticalMultiples
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The lower edge of each label modulo thirteen

A term too far below its threshold can be combined with short
representatives of label one to reach label twelve. Distinct
multiples in the prefix then fill the remaining deficit.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fifth_thirteen_sum {v : ℕ} {C : Finset ℕ}
    (hC : ∀ z ∈ C, z ≡ v [MOD 13]) : (∑ z ∈ C, z) ≡ C.card * v [MOD 13] := by
  induction C using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert y C hy ih =>
    rw [Finset.sum_insert hy, Finset.card_insert_of_notMem hy, Nat.succ_mul, Nat.add_comm _ v]
    exact (hC y (Finset.mem_insert_self _ _)).add
      (ih fun z hz => hC z (Finset.mem_insert_of_mem hz))

/-- Only the missing multiples and label-one sites through N matter,
even when the term being tested belongs to the longer interval. -/
theorem fifth_thirteen_edge {v g N : ℕ} {A : Finset ℕ} (h13 : ¬ 13 ∣ 12 * v)
    (hN : 2 * v + g ≤ N) (ha : Avoids A (12 * v))
    (hh0 : 1000000000 * ((fifthThirteenSites v N 0 \ A).card + 100) ≤ g)
    (hh1 : 1000000000 * ((fifthThirteenSites v N 1 \ A).card + 100) ≤ g) :
    ∀ y ∈ A, ∀ l : ℕ, l ≤ 12 → y ≡ l * v [MOD 13] → l * v ≤ y + g / 1000 := by
  rw [fifth_thirteen_sites_zero] at hh0
  let B := (fifthThirteenClass A v 1).filter (· ≤ 1 * v + g / 100000)
  have hc : 12 ≤ B.card := fifth_thirteen_near (by omega) hh1
  have hB (z : ℕ) (hz : z ∈ B) : z ∈ A ∧ z ≡ v [MOD 13] ∧ z ≤ v + g / 100000 := by
    obtain ⟨hz1, htop⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzA, hmod⟩ := Finset.mem_filter.mp hz1
    rw [one_mul] at hmod htop
    exact ⟨hzA, hmod, htop⟩
  intro y hy l hl hmod
  by_contra! hlow
  have hlpos : 0 < l := by
    by_contra! h
    rw [show l = 0 by omega, Nat.zero_mul] at hlow
    omega
  have hny : ¬ 13 ∣ y := by
    intro hd
    have hm : l * v ≡ 0 * v [MOD 13] := by
      rw [Nat.zero_mul]
      exact hmod.symm.trans hd.modEq_zero_nat
    have := fifth_thirteen_unique h13 hl (by decide : 0 ≤ 12) hm
    omega
  have hsize := Finset.pred_card_le_card_erase (s := B) (a := y)
  obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq (show 12 - l ≤ (B.erase y).card by omega)
  have hCB := hC.trans (Finset.erase_subset _ _)
  have hnot : y ∉ C := fun h => (Finset.mem_erase.mp (hC h)).1 rfl
  have heq : l * v + C.card * v = 12 * v := by
    rw [← Nat.add_mul, show l + C.card = 12 by omega]
  have hsub : insert y C ⊆ A \ multiplesInInterval N 13 := by
    intro z hz
    have h : z ∈ A ∧ ¬ 13 ∣ z := by
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact ⟨hy, hny⟩
      obtain ⟨hzA, hzm, _⟩ := hB z (hCB h)
      exact ⟨hzA, fun hd => h13 (dvd_mul_of_dvd_right ((hzm.dvd_iff (dvd_refl 13)).mp hd) 12)⟩
    refine Finset.mem_sdiff.mpr ⟨h.1, fun hm => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    exact h.2 (dvd_mul_right _ _)
  have hsum : ∑ z ∈ C, z ≤ C.card * (v + g / 100000) := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul C (fun z => z) (v + g / 100000)
      (fun z hz => (hB z (hCB hz)).2.2)
  rw [Nat.mul_add] at hsum
  have := Nat.mul_le_mul_right (g / 100000) (show C.card ≤ 11 by omega)
  have hle : (∑ z ∈ insert y C, z) ≤ 12 * v := by rw [Finset.sum_insert hnot]; omega
  apply forbid_deficit_of_multiples (k := 6) (by decide) ha hsub _ _ _ hle
  · apply (Nat.modEq_iff_dvd' hle).mp
    rw [Finset.sum_insert hnot, ← heq]
    exact hmod.add (fifth_thirteen_sum fun z hz => (hB z (hCB hz)).2.1)
  · rw [Finset.sum_insert hnot]
    omega
  · omega

end Erdos361.Reciprocal
