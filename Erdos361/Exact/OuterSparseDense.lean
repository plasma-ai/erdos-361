module

public import Erdos361.Exact.OuterSparseTwo
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Outer.Dense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A dense coset in the row modulo the minimum -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The majority lemma puts all nonzero labels in one class modulo the index. -/
private theorem dense_order {S : AddSubmonoid ℕ} {n x E k : ℕ} (hk : 10 ≤ k)
    (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hkE : k * E ≤ n)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hdense : ¬ SparsePhases S n x E (2 * k - 2)) :
    ∃ d ∈ Set.Iic (2 * k - 3), 0 < d ∧ d ∣ x ∧ ¬ d ∣ n ∧
      (rowResidues S d E).card ≤ 2 := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  obtain ⟨H, hnH, hHJ, g, hmaj⟩ : ∃ H : AddSubgroup (ZMod x), (n : ZMod x) ∉ H ∧
      H.index < 2 * k - 2 ∧ ∃ g : ZMod x,
        Nat.card H < 2 * ((rowResidues S x E).filter fun u => u - g ∈ H).card := by
    by_contra hcon
    apply hdense
    intro H hnH hHJ g
    by_contra hlt
    exact hcon ⟨H, hnH, hHJ, g, not_le.mp hlt⟩
  let d := H.index
  have hd : 0 < d := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hdx : d ∣ x := by simpa [Nat.card_zmod] using H.index_dvd_card
  have hdn : ¬ d ∣ n := not_index_dvd_of_natCast_notMem hnH
  refine ⟨d, show d ≤ 2 * k - 3 from by omega, hd, hdx, hdn, ?_⟩
  have hone : ((rowResidues S d E).erase 0).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha₀, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hb₀, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨huE, huS⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvE, hvS⟩ := Finset.mem_filter.mp hv
    have hsub := sub_mem_of_majority (by omega) hn hxS hx (by omega) hdiv (by omega) hmaj
      (natCast_mem_rowResidues huS (Nat.le_of_lt_succ (Finset.mem_range.mp huE)))
      (natCast_mem_rowResidues hvS (Nat.le_of_lt_succ (Finset.mem_range.mp hvE)))
      (fun h => ha₀ ((ZMod.natCast_eq_zero_iff u d).mpr ((natCast_mem_iff_index_dvd H u).mp h)))
      (fun h => hb₀ ((ZMod.natCast_eq_zero_iff v d).mpr ((natCast_mem_iff_index_dvd H v).mp h)))
    have hint : (((u : ℤ) - (v : ℤ) : ℤ) : ZMod x) ∈ H := by
      push_cast
      exact hsub
    rw [intCast_mem_iff_index_dvd] at hint
    exact ((ZMod.natCast_eq_natCast_iff v u d).mpr (Nat.modEq_iff_dvd.mpr hint)).symm
  have := Finset.card_erase_add_one (zero_mem_rowResidues S d E)
  omega

/-- A nonsparse subsequence forces one fixed order below the prime limit. -/
theorem outer_sparse_dense {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {k : ℕ} (D : OuterProfileData U S P a s k) (hg : OuterGcd U S s)
    (hk : 10 ≤ k)
    (hdense : ∀ᶠ n in U, ¬ SparsePhases (S n) n (leastPositive (S n)) ⌊s * n⌋₊ (2 * k - 2)) :
    OuterProfileTwo U S s k := by
  have hks : (k : ℝ) * s ≤ 1 := by
    have hk₀ : 0 < k := by omega
    have h := mul_le_mul_of_nonneg_left D.hu.le (Nat.cast_nonneg k)
    rwa [mul_one_div_cancel (by positivity)] at h
  have hs₀ := D.ha.trans D.hs
  have hrow : ∀ᶠ n in U, ∃ d ∈ Set.Iic (2 * k - 3), 0 < d ∧ d ∣ leastPositive (S n) ∧
      ¬ d ∣ n ∧ (rowResidues (S n) d ⌊s * n⌋₊).card ≤ 2 := by
    filter_upwards [D.hP.omits, D.hx, D.hd, hdense] with n hn hx hdiv hd
    refine dense_order hk hn (leastPositive_mem_of_pos hx) hx ?_ hdiv hd
    have hfl := Nat.floor_le (mul_nonneg hs₀ (Nat.cast_nonneg n))
    exact_mod_cast (show (k : ℝ) * ⌊s * n⌋₊ ≤ n by
      nlinarith only [mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg k),
        mul_le_mul_of_nonneg_right hks (Nat.cast_nonneg n)])
  obtain ⟨d, hlimit, h⟩ :=
    (Ultrafilter.eventually_exists_mem_iff (f := U) (Set.finite_Iic (2 * k - 3))).mp hrow
  obtain ⟨_, hd, -⟩ := h.exists
  exact outer_sparse_two D hk hg hd hlimit (h.mono fun _ hn => hn.2)

end Erdos361.Reciprocal
