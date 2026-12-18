module

public import Erdos361.Exact.FifthProfileTopsTwo
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # The direct shifted quotient of order eight -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- With a nonzero label, the zero class uses at most half the
cutoff. Each of the other two possible labels hits in four copies. -/
theorem fifth_profile_shift_eight (D : FifthProfileData U S P a s) (hg : FifthGcd U S (4 / 21))
    (ha : a ≤ 5 / 42) {r : ZMod 8} (hc : Band5ShiftedCase U S 8 8 r) :
    FifthProfileTwo U S := by
  have hP := D.hP
  have hn := D.hd.mono fun _ h => (by norm_num : 4 ∣ 420).trans h
  have hfib := hc.fiber.mono fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.2)
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  have hmiss := eventually_not_wordSum_of_halfFull hP ht (by norm_num) (k := 3) (by norm_num) hfib
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊
  by_cases hsmall : A.card ≤ 2
  · refine fifth_profile_tops_two hg (Or.inl rfl : 8 = 8 ∨ 8 = 9) ?_
    filter_upwards [hc.fiber, hA] with n hf hAn
    exact ⟨hf.2.1, hf.2.2.1, by rwa [hAn]⟩
  exfalso
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 8
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := (hn.and hc.fiber).mono fun n h => by
    rw [← ZMod.natCast_mod]
    have : n % 8 = 4 := by have := h.1; have := h.2.2.2.1; omega
    rw [this]
    norm_num
  obtain ⟨n, ⟨-, -, -, hcard⟩, ⟨-, -, hS, -⟩, hm, hAn, hbₙ⟩ :=
    (hc.fiber.and (hc.row.and (hmiss.and (hA.and hb)))).exists
  rw [hAn] at hS
  rw [hAn, hbₙ] at hm
  have hr : r ∈ A := hAn ▸ mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by omega)
  have hrows := packingRows_of_profile hP (by norm_num) ht (by linarith : a ≤ 4 / 21)
    (hc.row.mono fun _ h => h.1) hL hA hb
  have hshift := shiftedRows_of_labelTail hP (by norm_num) ht hL hA hb (by norm_num)
    (halfFull_labelTail (by norm_num) ht hfib)
  have hr0 := (band5_eight_shifted_labels hr hm).1
  have hfour := (band5_eight_shifted_labels hr hm).2
  rw [hr0, add_zero] at hshift
  -- Four copies of each nonzero label reach the target.
  have hword (c : ZMod 8) (hc : c ∈ A) (hc0 : c ≠ 0) :
      (∀ y ∈ List.replicate 4 c, y ∈ A) ∧ (List.replicate 4 c).sum = 4 := by
    exact ⟨fun y hy => List.eq_of_mem_replicate hy ▸ hc, by
      rw [List.sum_replicate]
      exact hfour c hc hc0⟩
  have hcμ (c : ZMod 8) (hc : c ∈ A.erase 0) : μ c ≤ 1 / 28 := by
    obtain ⟨hmem, hsum⟩ := hword c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
    have h := hshift (List.replicate 4 c) hmem (by simpa using hsum)
    simp only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] at h
    norm_num at h
    linarith
  have hsum : ∑ c, μ c = μ 0 + ∑ c ∈ A.erase 0, μ c := by
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun c _ hc => hrows.zero_of_notMem c hc)]
    exact (Finset.sum_insert (Finset.notMem_erase 0 A)).symm.trans
      (congrArg (fun B : Finset (ZMod 8) => ∑ c ∈ B, μ c) (Finset.insert_erase hS.zero_mem)) |>.symm
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  push_cast at hsum
  rcases (A.erase 0).eq_empty_or_nonempty with he | ⟨c, hc⟩
  · have := Finset.card_erase_add_one hS.zero_mem
    rw [he, Finset.card_empty] at this
    omega
  -- A nonzero label gives a four-copy word, so the zero label cannot be dense.
  have hzero : 2 * μ 0 ≤ 4 / 21 := by
    by_contra! h
    obtain ⟨hmem, hsum⟩ := hword c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
    have hz := hrows.zero h (List.replicate 4 c) hmem hsum
    simp only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] at hz
    norm_num at hz
    linarith [hrows.nonneg c]
  have hcard : (A.erase 0).card ≤ 2 := by
    have := Finset.card_erase_add_one hS.zero_mem
    have := hS.card
    omega
  have hcardR : ((A.erase 0).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have hle : ∑ c ∈ A.erase 0, μ c ≤ ((A.erase 0).card : ℝ) * (1 / 28) := by
    calc ∑ c ∈ A.erase 0, μ c ≤ ∑ _c ∈ A.erase 0, (1 / 28 : ℝ) := Finset.sum_le_sum hcμ
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith [D.hj]

end Erdos361.Reciprocal
