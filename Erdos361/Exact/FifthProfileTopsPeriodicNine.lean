module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.Exact.FifthProfileTopsTwo
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Outer.LowBands.Packing
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.LowBands.Band5PhaseMass
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Missing order nine at the fifth join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {d : ℕ} {r : ZMod d}

/-- Two distinct nonzero labels either have an absent sum, both have
absent doubles, or generate the subgroup of order three. -/
private theorem nine_pair :
    ∀ i j : ZMod 9, i ≠ 0 → j ≠ 0 → i ≠ j →
      i + j ∉ [0, i, j] ∨ (i + i ∉ [0, i, j] ∧ j + j ∉ [0, i, j]) ∨
      (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem fifth_profile_tops_periodic_nine (D : FifthProfileData U S P a s)
    (hg : FifthGcd U S (4 / 21)) (ha : a ≤ 5 / 42) (hc : Band5ShiftedCase U S d 9 r)
    (hlt : 9 < d) (h9 : ∀ᶠ n : ℕ in U, ¬ 9 ∣ n) : FifthProfileTwo U S := by
  classical
  rcases U.em fun n => (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2 with hsmall | hlarge
  · exact fifth_profile_tops_two hg (Or.inr rfl)
      ((hc.row.and (h9.and hsmall)).mono fun _ h => ⟨h.1.1, h.2⟩)
  exfalso
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨μ, z, hL⟩ := exists_labelProfile (S := S) U ht 9
  obtain ⟨n, hn, hAn, hl, -, hr, hS, hW⟩ := (D.hd.and (hA.and (hlarge.and hc.row))).exists
  rw [hAn] at hl hr hS hW
  have hcard : A.card = 3 := by have := hS.card; omega
  have hAE : (A.erase 0).card = 2 := by have := Finset.card_erase_add_one hS.zero_mem; omega
  obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hAE
  have hi0 := Finset.ne_of_mem_erase (show i ∈ A.erase 0 by simp [hpair])
  have hj0 := Finset.ne_of_mem_erase (show j ∈ A.erase 0 by simp [hpair])
  have hAeq : A = {0, i, j} := by rw [← Finset.insert_erase hS.zero_mem, hpair]
  have hAne : A ≠ {0, 3, 6} := by
    intro h
    have hb : (n : ZMod 9) = 0 ∨ (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
      rw [← ZMod.natCast_mod]
      have : n % 9 = 0 ∨ n % 9 = 3 ∨ n % 9 = 6 := by omega
      rcases this with h | h | h <;> rw [h] <;> simp
    have hhit := (by decide : ∀ b r : ZMod 9, b = 0 ∨ b = 3 ∨ b = 6 → r ∈ [0, 3, 6] →
      b - (r + r) ∈ [0, 3, 6]) _ (ZMod.cast r) hb (by simpa [h] using hr)
    exact hW ⟨[(n : ZMod 9) - (ZMod.cast r + ZMod.cast r)], by simp,
      by simpa [h] using hhit, by simp⟩
  have hfib (c : ZMod 9) : ∀ᶠ n in U, 0 < leastPositive (S n) ∧ 9 ∣ leastPositive (S n) ∧
      2 * (windowFiber (S n) (leastPositive (S n)) 9 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 9 := by
    filter_upwards [D.hx, hc.row, h9, hc.sparse 9 (by norm_num) hlt] with n hx hn hn9 h
    exact ⟨hx, hn.1, h hn.1 hn9 c⟩
  have hstrip (c : ZMod 9) : μ c ≤ (4 / 21 - labelCostScale (4 / 21) μ z c) / 2 + a / 4 := by
    by_cases hμ : 0 < μ c
    · obtain ⟨m, hm, hlim⟩ := hL.least c hμ
      rw [labelCostScale, ite_eq_left hμ]
      exact band5_labelMass_le_halfStrip D.hP ht (by norm_num) hL hlim
        (hm.mono fun _ h => ⟨(mem_labelMembers.mp h.1).2.1, h.2⟩) (hfib c)
    rw [labelCostScale, ite_eq_right hμ]
    linarith [D.ha]
  have hzero : μ 0 ≤ 2 / 21 - a / 4 := by
    by_cases hμ : 0 < μ 0
    · have hz := (labelPacking (by norm_num) D.hP ht hL hμ).2
      have hs := hstrip 0
      rw [labelCostScale, ite_eq_left hμ] at hs
      linarith
    linarith
  have hpair : μ i + μ j ≤ 2 / 21 + a / 2 := by
    have hclosure (u v : ZMod 9) (hu : u ∈ A) (hv : v ∈ A) (h : u + v ∉ A) :
        μ u + μ v ≤ 2 / 21 + a / 2 := by
      have hsum := closure_cost_le D.hP (by norm_num) ht hL hA
        (fun k : Fin 2 => if k = 0 then u else v) (by intro k; split <;> assumption)
        (by simpa [Fin.sum_univ_two] using h)
      simp [Fin.sum_univ_two] at hsum
      linarith [hstrip u, hstrip v]
    have hi : i ∈ A := by simp [hAeq]
    have hj : j ∈ A := by simp [hAeq]
    rcases nine_pair i j hi0 hj0 hij with h | ⟨h, h'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hclosure i j hi hj (by simpa [hAeq] using h)
    · have hi' := hclosure i i hi hi (by simpa [hAeq] using h)
      have hj' := hclosure j j hj hj (by simpa [hAeq] using h')
      linarith
    · exact (hAne hAeq).elim
    · exact (hAne (by rwa [Finset.pair_comm (3 : ZMod 9) 6])).elim
  have hsum := sum_labelMass D.hP.toIsProfile hL
  rw [← Finset.sum_subset (Finset.subset_univ A)
    (fun c _ hc => labelMass_eq_zero_of_notMem hL hA hc), hAeq,
    Finset.sum_insert (by simp [hi0.symm, hj0.symm]), Finset.sum_pair hij] at hsum
  norm_num at hsum
  have hlo : 2 / 21 ≤ a := by linarith [D.hj]
  -- The least member is at least half the cutoff in the limit.
  -- The last window therefore accounts for the entire prefix.
  have hy := leastPositive_actualPeriod D.hP (by linarith)
  have hlim := Shared.projectedPrefixLimit U S P _ a D.hP.toIsProfile hy
    (fun n => ⌊(4 / 21 : ℝ) * n⌋₊) (4 / 21)
    (Shared.tendsto_div_of_abs_sub_le D.hP.le_atTop
      (Eventually.of_forall (Shared.abs_floor_sub_le (by norm_num))))
  rw [windowMass, Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    (4 / 21 - a) (by linarith), sub_zero] at hlim
  have hbound : 6 * P (4 / 21) ≤ a := by
    apply le_of_tendsto_of_tendsto (hlim.const_mul 6) D.hP.scale
    filter_upwards [hfib 0, hfib i, hfib j, hA] with n h0 hi hj hn
    have hrow := card_rowResidues_le_sum_windowFiber (Y := ⌊(4 / 21 : ℝ) * n⌋₊)
      (leastPositive_mem h0.1) h0.1 h0.2.1
    rw [hn, hAeq, Finset.sum_insert (by simp [hi0.symm, hj0.symm]),
      Finset.sum_pair hij] at hrow
    have hc' : 6 * (rowResidues (S n) (leastPositive (S n)) ⌊(4 / 21 : ℝ) * n⌋₊).card ≤
        leastPositive (S n) := by
      have := h0.2.2
      have := hi.2.2
      have := hj.2.2
      omega
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc') (Nat.cast_nonneg n)
  linarith [D.hj]

end Erdos361.Reciprocal
