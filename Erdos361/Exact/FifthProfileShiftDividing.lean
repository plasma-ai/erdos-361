module

public import Erdos361.Exact.FifthProfileShift
import all Erdos361.UpperBound.Outer.LowBands.Band5PeriodicEight
import all Erdos361.UpperBound.Outer.LowBands.Band5PeriodicNine
import Erdos361.UpperBound.Outer.LowBands.Band5LevRows
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Dividing shifted quotients of orders eight and nine -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A three-label row at nine has a strict gap from the join rate.
The two possible relative positions of the labels give short completions
of the dense-span words. -/
private theorem fifth_dividing_nine_three (hP : StandingProfile U S P a)
    (ha : a ≤ 4 / 21) (hn : ∀ᶠ n : ℕ in U, 9 ∣ n) {r : ZMod 9}
    (hrow : ∀ᶠ n : ℕ in U, 9 ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card = 3 ∧
      ¬ WordSum (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 9) - (r + r))) :
    P (4 / 21) < 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  have hd : 0 < (9 : ℕ) := by norm_num
  have hdiv := hrow.mono fun _ h => h.1
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 9
  have hb := hn.mono fun n h => (ZMod.natCast_eq_zero_iff n 9).mpr h
  obtain ⟨n, ⟨-, hr, hcard, hW⟩, hAn, hbn⟩ := (hrow.and (hA.and hb)).exists
  rw [hAn] at hr hcard hW
  rw [hbn, zero_sub] at hW
  have h0 : (0 : ZMod 9) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  have hAE : (A.erase 0).card = 2 := by have := Finset.card_erase_add_one h0; omega
  obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hAE
  have hi0 := Finset.ne_of_mem_erase (show i ∈ A.erase 0 by simp [hpair])
  have hj0 := Finset.ne_of_mem_erase (show j ∈ A.erase 0 by simp [hpair])
  have hAeq : A = {0, i, j} := by rw [← Finset.insert_erase h0, hpair]
  have hmiss : -(r + r) ∉ band5_nine_dividing_triples i j := by
    intro hh
    simp only [band5_nine_dividing_triples, List.mem_flatMap, List.mem_map] at hh
    obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hh
    have hmem (q : ZMod 9) (hq : q ∈ [0, i, j]) : q ∈ A := by simpa [hAeq] using hq
    exact hW ⟨[x, y, z], by simp, by simp [hmem x hx, hmem y hy, hmem z hz], by
      simpa [add_assoc] using hxyz⟩
  have hshape := band5_nine_dividing_shapes i j r hi0 hj0 hij (by simpa [hAeq] using hr) hmiss
  obtain ⟨c, q, hc0, hq0, hcq, hA', habs⟩ :
      ∃ c q : ZMod 9, c ≠ 0 ∧ q ≠ 0 ∧ c ≠ q ∧ A = {0, c, q} ∧
        ((q = (2 : ℕ) • c ∧ (3 : ℕ) • c ∉ A ∧ (2 : ℕ) • q ∉ A) ∨
          (q = (4 : ℕ) • c ∧ (2 : ℕ) • c ∉ A ∧ (2 : ℕ) • q ∉ A)) := by
    rcases hshape with h | h
    · exact ⟨i, j, hi0, hj0, hij, hAeq, by simpa [band5_nine_dividing_shape, hAeq] using h⟩
    · have hAeq' : A = {0, j, i} := by rw [hAeq, Finset.pair_comm i j]
      exact ⟨j, i, hj0, hi0, hij.symm, hAeq', by simpa [band5_nine_dividing_shape, hAeq'] using h⟩
  have hc : c ∈ A := by simp [hA']
  have hq : q ∈ A := by simp [hA']
  have hrows := packingRows_of_profile hP hd ht ha hdiv hL hA hb
  have hzero : 2 * μ 0 ≤ 4 / 21 := by
    by_contra! h
    have hz := hrows.zero h [] (by simp) (by simp)
    norm_num at hz
    linarith
  -- An absent pure word gives a lower bound on the label's first scale.
  have honset (i : ZMod 9) (hi : i ∈ A) (hm : 0 < μ i) (j : ℕ) (hj : j • i ∉ A) :
      4 / 21 ≤ (j : ℝ) * lam i := by
    have hclos := closure_cost_le hP hd ht hL hA (fun _ : Fin j => i) (fun _ => hi)
      (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hj)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      labelCostScale, ite_eq_left hm] using hclos
  have htailRow (i : ZMod 9) (W : ℝ) (hWlo : 2 / 21 ≤ W)
      (hW : 4 / 21 - lam i ≤ W) (hdense : W < 2 * μ i) (h : ℕ) (hh : 4 ≤ h)
      (w : List (ZMod 9)) (hw : ∀ y ∈ w, y ∈ A) (hws : h • i + w.sum = 0) :
      h * μ i + (w.map μ).sum + 1 ≤ (h + w.length) * (4 / 21) := by
    have hμ : 0 < μ i := by linarith
    have hh' : (4 : ℝ) ≤ h := by exact_mod_cast hh
    refine spanDensePackingLevRow_of_profile hP hd ht hdiv hL hA hb hμ hW hdense
      (h := h) (by omega) ?_ w hw hws
    intro y hy _
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ h - 4 by linarith) (show 0 ≤ y by linarith)]
  have hmass (i : ZMod 9) (hi : i ∈ A) (hqi : (2 : ℕ) • i ∉ A) (h : ℕ) (hh : 4 ≤ h)
      (w : List (ZMod 9)) (hw : ∀ y ∈ w, y ∈ A) (hws : h • i + w.sum = 0)
      (hcap : ∀ M : ℝ, 1 / 21 < M → h * M + 1 > (h + w.length) * (4 / 21)) :
      μ i ≤ 1 / 21 := by
    by_contra! hμ
    have hone := honset i hi (by linarith) 2 hqi
    have hrow := htailRow i (2 / 21) (by norm_num) (by norm_num at hone; linarith)
      (by linarith) h hh w hw hws
    have hnonneg (v : List (ZMod 9)) : 0 ≤ (v.map μ).sum := by
      induction v with
      | nil => simp
      | cons y v ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (hrows.nonneg y) ih
    linarith [hcap _ hμ, hnonneg w]
  have h9 (i : ZMod 9) : (9 : ℕ) • i = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hsum : ∑ z, μ z = μ 0 + μ c + μ q := by
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun z _ hz => hrows.zero_of_notMem z hz),
      hA', Finset.sum_insert (by simp [hc0.symm, hq0.symm]), Finset.sum_pair hcq, add_assoc]
  have hbound : μ 0 + μ c + μ q < 9 / 42 := by
    rcases habs with ⟨hq2, hcabs, hqabs⟩ | ⟨hq4, hcabs, hqabs⟩
    · have hqtarget : (4 : ℕ) • q + ([c] : List (ZMod 9)).sum = 0 := by
        rw [hq2]
        simp only [List.sum_cons, List.sum_nil, add_zero]
        have hc9 := h9 c
        abel_nf at hc9 ⊢
        exact hc9
      have hqμ := hmass q hq hqabs 4 (by norm_num) [c] (by simp [hc]) hqtarget
        (by intro M hM; norm_num; linarith)
      by_cases hcμ : μ c ≤ 4 / 63
      · linarith
      have hcOnset := honset c hc (by linarith) 3 hcabs
      have htarget : (5 : ℕ) • c + ([q, q] : List (ZMod 9)).sum = 0 := by
        rw [hq2]
        simp only [List.sum_cons, List.sum_nil, add_zero]
        have hc9 := h9 c
        abel_nf at hc9 ⊢
        exact hc9
      have hrow := htailRow c (8 / 63) (by norm_num) (by norm_num at hcOnset; linarith)
        (by linarith) 5 (by norm_num) [q, q] (by simp [hq]) htarget
      norm_num at hrow
      linarith
    · have hctarget : (5 : ℕ) • c + ([q] : List (ZMod 9)).sum = 0 := by
        rw [hq4]
        simp only [List.sum_cons, List.sum_nil, add_zero]
        have hc9 := h9 c
        abel_nf at hc9 ⊢
        exact hc9
      have hqtarget : (4 : ℕ) • q + ([c, c] : List (ZMod 9)).sum = 0 := by
        rw [hq4]
        simp only [List.sum_cons, List.sum_nil, add_zero]
        have hc18 : (18 : ℕ) • c = 0 := by rw [show (18 : ℕ) = 2 * 9 by norm_num, mul_nsmul, h9]
        abel_nf at hc18 ⊢
        exact hc18
      have hcμ := hmass c hc hcabs 5 (by norm_num) [q] (by simp [hq]) hctarget
        (by intro M hM; norm_num; linarith)
      have hqμ := hmass q hq hqabs 4 (by norm_num) [c, c] (by simp [hc]) hqtarget
        (by intro M hM; norm_num; linarith)
      linarith
  rw [← hsum, sum_labelMass hP.toIsProfile hL] at hbound
  push_cast at hbound
  linarith

private theorem fifth_dividing_eight (D : FifthProfileData U S P a s)
    (ha : a ≤ 5 / 42) (hn : ∀ᶠ n : ℕ in U, 8 ∣ n) {r : ZMod 8}
    (hrow : ∀ᶠ n : ℕ in U, 8 ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      Support 8 3 (rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 8) - (r + r))) :
    False := by
  refine fifth_profile_shift_two_labels D ha (Or.inr (Or.inl rfl)) hn (q := r) ?_
  filter_upwards [hn, hrow] with n hn hrow
  obtain ⟨hdx, hr, hS, hW⟩ := hrow
  refine ⟨hdx, hr, ?_, hW⟩
  by_contra! hcard
  have hcard3 : (rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊).card = 3 := by have := hS.card; omega
  set A := rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊
  have h0 : (0 : ZMod 8) ∈ A := hS.zero_mem
  have hAE : (A.erase 0).card = 2 := by have := Finset.card_erase_add_one h0; omega
  obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hAE
  have hi0 := Finset.ne_of_mem_erase (show i ∈ A.erase 0 by simp [hpair])
  have hj0 := Finset.ne_of_mem_erase (show j ∈ A.erase 0 by simp [hpair])
  have hAeq : A = {0, i, j} := by rw [← Finset.insert_erase h0, hpair]
  have hhit := band5_eight_zero_has_three_word i j r hi0 hj0 hij (by simpa [hAeq] using hr)
  simp only [List.mem_flatMap, List.mem_map] at hhit
  obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hhit
  have hmem (q : ZMod 8) (hq : q ∈ [0, i, j]) : q ∈ A := by simpa [hAeq] using hq
  apply hW
  rw [(ZMod.natCast_eq_zero_iff n 8).mpr hn, zero_sub]
  exact ⟨[x, y, z], by simp, by simp [hmem x hx, hmem y hy, hmem z hz], by
    simpa [add_assoc] using hxyz⟩

/-- A dividing projection of order eight or nine cannot meet the
join rate, even with a majority at the original order. -/
theorem fifth_profile_shift_dividing (D : FifthProfileData U S P a s)
    (_hg : FifthGcd U S (4 / 21)) (ha : a ≤ 5 / 42) {d e : ℕ} {r : ZMod d}
    (hc : Band5ShiftedCase U S d e r) (he : e = 8 ∨ e = 9) (hn : ∀ᶠ n : ℕ in U, e ∣ n) :
    FifthProfileTwo U S := by
  exfalso
  rcases he with rfl | rfl
  · exact fifth_dividing_eight D ha hn (r := ZMod.cast r) hc.row
  rcases U.em fun n => (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2 with hs | hs
  · exact fifth_profile_shift_two_labels D ha (Or.inr (Or.inr rfl)) hn (q := ZMod.cast r)
      ((hc.row.and hs).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2.2⟩)
  refine D.hj.not_gt (fifth_dividing_nine_three D.hP (by linarith) hn (r := ZMod.cast r) ?_)
  filter_upwards [hc.row, hs] with n h hcard
  have := h.2.2.1.card
  exact ⟨h.1, h.2.1, by omega, h.2.2.2⟩

end Erdos361.Reciprocal
