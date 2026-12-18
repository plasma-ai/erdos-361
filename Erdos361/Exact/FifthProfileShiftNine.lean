module

public import Erdos361.Exact.FifthProfileTopsTwo
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import all Erdos361.UpperBound.Outer.LowBands.Band5Nine
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith

/-! # The direct shifted quotient of order nine -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- At three labels the four-copy cost and the second label's
shifted word give a strict gap, including the eight-copy case. -/
theorem fifth_profile_shift_nine (D : FifthProfileData U S P a s) (hg : FifthGcd U S (4 / 21))
    (ha : a ≤ 5 / 42) {r : ZMod 9} (hc : Band5ShiftedCase U S 9 9 r) :
    FifthProfileTwo U S := by
  have hP := D.hP
  have hn := D.hd.mono fun _ h => (by norm_num : 3 ∣ 420).trans h
  rcases U.em fun n => (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2 with hsmall | hlarge
  · refine fifth_profile_tops_two hg (Or.inr rfl : 9 = 8 ∨ 9 = 9) ?_
    exact (hc.fiber.and hsmall).mono fun _ h => ⟨h.1.2.1, h.1.2.2.1, h.2⟩
  exfalso
  have hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 9 ∣ leastPositive (S n) ∧ ¬ 9 ∣ n ∧
      leastPositive (S n) / 9 <
        2 * (windowFiber (S n) (leastPositive (S n)) 9 ⌊(4 / 21 : ℝ) * n⌋₊ r).card ∧
      (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card = 3 := by
    filter_upwards [hc.fiber, hc.row, hlarge] with n hf hq h
    have := hq.2.2.1.card
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, by omega⟩
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  have hd : 0 < (9 : ℕ) := by norm_num
  have hfib := hrow.mono fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.2.1)
  have hmiss := eventually_not_wordSum_of_halfFull hP ht hd (k := 3) (by norm_num) hfib
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 9
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 9
  obtain ⟨n, ⟨-, -, hn9, hcard, hs⟩, hn3, hm, hAn, hbn⟩ :=
    (hrow.and (hn.and (hmiss.and (hA.and hb)))).exists
  rw [hAn] at hs
  rw [hAn, hbn] at hm
  have h0 : 0 ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  have hr : r ∈ A := hAn ▸ mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by omega)
  have hb36 : b = 3 ∨ b = 6 := by
    rw [← hbn, ← ZMod.natCast_mod]
    have : n % 9 = 3 ∨ n % 9 = 6 := by omega
    rcases this with h | h <;> rw [h] <;> simp
  -- Separate the two nonzero labels, writing the one other than the majority label as `q`.
  have herase : (A.erase 0).card = 2 := by have := Finset.card_erase_add_one h0; omega
  obtain ⟨i, j, hij, heq⟩ := Finset.card_eq_two.mp herase
  have hi0 := Finset.ne_of_mem_erase (show i ∈ A.erase 0 by simp [heq])
  have hj0 := Finset.ne_of_mem_erase (show j ∈ A.erase 0 by simp [heq])
  have hAeq : A = {0, i, j} := by rw [← Finset.insert_erase h0, heq]
  have hrl : r ∈ [0, i, j] := by simpa [hAeq] using hr
  have htm : b - (r + r) ∉ band5_nine_triples i j := fun h => hm (wordSum_three_of_mem hAeq h)
  obtain ⟨hbt, h4, hwords⟩ := band5_nine_three_words b i j r hb36 hi0 hj0 hij hrl htm
  obtain ⟨q, hq0, hqr, hAq, hqword⟩ :
      ∃ q : ZMod 9, q ≠ 0 ∧ q ≠ r ∧ A = {0, q, r} ∧
        (((8 : ℕ) • q = b - (r + r) ∧ (3 : ℕ) • q = b) ∨ (5 : ℕ) • q = b - (r + r) ∨
          r + (3 : ℕ) • q = b - (r + r)) := by
    rcases hwords with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
    · exact ⟨j, hj0, hij.symm, by rw [hAeq, Finset.pair_comm r j], hw⟩
    · exact ⟨i, hi0, hij, hAeq, hw⟩
  have hbword : WordSum A 3 b := wordSum_three_of_mem hAeq hbt
  -- A label whose doubled complement has a three-copy word is at most half full.
  have hsparse (c : ZMod 9) (hc : WordSum A 3 (b - (c + c))) :
      ∀ᶠ n : ℕ in U, 2 * (windowFiber (S n) (leastPositive (S n)) 9 ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / 9 := by
    filter_upwards [hP.omits, hrow, hA, hb] with n hn hn' hAn hbn
    have hcut : 5 * ⌊(4 / 21 : ℝ) * n⌋₊ ≤ n := by
      have hfl : (⌊(4 / 21 : ℝ) * n⌋₊ : ℝ) ≤ (4 / 21 : ℝ) * n := Nat.floor_le (by positivity)
      exact_mod_cast (show (5 : ℝ) * ⌊(4 / 21 : ℝ) * n⌋₊ ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact le_of_not_gt fun h => not_wordSum_of_halfFull hn (leastPositive_mem hn'.1) hn'.1 hd
      hn'.2.1 h hcut (by rwa [hAn, hbn])
  have hxE : ∀ᶠ n : ℕ in U, leastPositive (S n) ≤ ⌊(4 / 21 : ℝ) * n⌋₊ := by
    filter_upwards [hrow] with n h
    by_contra! hlt
    have hsingleton : rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊ = {0} := by
      apply Finset.Subset.antisymm
      · intro c hc
        obtain ⟨y, hyE, hyS, rfl⟩ := mem_rowResidues_iff.mp hc
        have hy0 : y = 0 := by
          by_contra! hy0
          have hxy : leastPositive (S n) ≤ y := Nat.sInf_le ⟨Nat.pos_of_ne_zero hy0, hyS⟩
          exact (not_le_of_gt hlt) (hxy.trans hyE)
        simp [hy0]
      · exact Finset.singleton_subset_iff.mpr (zero_mem_rowResidues _ _ _)
    simp [hsingleton] at h
  have hz := band5_halfStripMass hP hL (r := 0) hP.scale (by
    filter_upwards [hrow, hxE, hsparse 0 (by simpa using hbword)] with n h hxE hf
    exact ⟨h.1, h.2.1, hxE, fun y hy =>
      Nat.sInf_le ⟨(mem_labelMembers.mp hy).1, (mem_labelMembers.mp hy).2.2.1⟩, hf⟩)
  have ha0 : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hrows := packingRows_of_profile hP hd ht (by linarith : a ≤ 4 / 21) (hrow.mono fun _ h => h.2.1) hL hA hb
  have htail := halfFull_labelTail hd ht hfib
  have hshift := shiftedRows_of_labelTail hP hd ht hL hA hb (by norm_num) htail
  have hr0 : r ≠ 0 := by
    intro h
    have : b = 0 := by simpa [h, eq_comm] using h4
    rcases hb36 with rfl | rfl <;> contradiction
  have hq : q ∈ A := by simp [hAq]
  have htotal : ∑ c, μ c = μ 0 + μ q + μ r := by
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun c _ hc => hrows.zero_of_notMem c hc), hAq,
      Finset.sum_insert (by simp [hq0.symm, hr0.symm]), Finset.sum_pair hqr, add_assoc]
  have hrep (j : ℕ) (hj : j • r = b - (r + r)) :
      j * μ r + 1 ≤ j * (4 / 21) + 2 * (4 / 21) := by
    have := hshift (List.replicate j r) (fun c hc => List.eq_of_mem_replicate hc ▸ hr)
      (by rw [List.sum_replicate, hj]; abel)
    simpa only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] using this
  have hrμ := hrep 4 h4
  norm_num at hrμ
  have hbound : μ 0 + μ q + μ r < 9 / 42 := by
    rcases hqword with ⟨h8, h3⟩ | h5 | hmix
    · -- Eight copies force a lower onset in the second half-full strip.
      by_cases hμ : 0 < μ q
      swap
      · linarith [hrows.nonneg q]
      obtain ⟨L, hLmem, hlim⟩ := hL.least q hμ
      have hqhit : WordSum A 3 (b - (q + q)) :=
        ⟨[q], by simp, by simp [hq], by rw [← h3]; simp [nsmul_eq_mul]; ring⟩
      have hqstrip := band5_halfStripMass hP hL hlim (by
        filter_upwards [hrow, hLmem, hsparse q hqhit] with n hn hL hf
        exact ⟨hn.1, hn.2.1, (mem_labelMembers.mp hL.1).2.1, hL.2, hf⟩)
      have honset := one_le_tail_add_cost hP hd ht hL hA hb (by norm_num) htail
        (fun _ : Fin 8 => q) (fun _ => hq) (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [h8]
          abel)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        labelCostScale, ite_eq_left hμ] at honset
      linarith
    · have hmass := hshift (List.replicate 5 q) (fun c hc => List.eq_of_mem_replicate hc ▸ hq)
        (by rw [List.sum_replicate, h5]; abel)
      simp only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] at hmass
      norm_num at hmass
      linarith
    · have hmass := hshift (r :: List.replicate 3 q) (by simp [hq, hr])
        (by rw [List.sum_cons, List.sum_replicate, hmix]; abel)
      simp at hmass
      norm_num at hmass
      linarith [hrows.nonneg q]
  rw [← htotal, sum_labelMass hP.toIsProfile hL] at hbound
  push_cast at hbound
  linarith [D.hj]

end Erdos361.Reciprocal
