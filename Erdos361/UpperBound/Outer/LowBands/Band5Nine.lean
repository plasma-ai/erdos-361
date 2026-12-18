module

public import Erdos361.UpperBound.Outer.LowBands.Band5ShiftedSmall
import Erdos361.UpperBound.Outer.LowBands.Strips
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! # Three occupied labels at order nine

A missing order nine with a majority and an aperiodic shifted word has at most three labels.
For three labels the target is a sum of three of them, so the zero fiber is at most half full.
The nonzero labels have a four-copy shifted word and one of three additional short word
constraints. In the eight-copy case a second half strip uses the shifted onset.
-/

@[expose] public section

open Filter Topology

namespace Erdos361

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Half fullness bounds the mass by half the width above a specified lower endpoint, plus
one quarter of the least-positive scale. -/
private theorem band5_halfStripMass (hP : StandingProfile U S P a) {μ lam : ZMod 9 → ℝ}
    (hL : LabelProfile U S (4 / 21) 9 μ lam) {r : ZMod 9} {L : ℕ → ℕ} {ℓ : ℝ}
    (hlim : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 ℓ))
    (h : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 9 ∣ leastPositive (S n) ∧
      L n ≤ ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      (∀ y ∈ labelMembers (S n) ⌊(4 / 21 : ℝ) * n⌋₊ 9 r, L n ≤ y) ∧
      2 * (windowFiber (S n) (leastPositive (S n)) 9 ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / 9) :
    4 * μ r ≤ 2 * (4 / 21 - ℓ) + a := by
  have herr : Tendsto (fun n : ℕ => (36 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left hP.le_atTop
  have hfour : Tendsto (fun _ : ℕ => (4 : ℝ)) U (𝓝 4) := tendsto_const_nhds
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) U (𝓝 2) := tendsto_const_nhds
  have hcut : Tendsto (fun _ : ℕ => (4 / 21 : ℝ)) U (𝓝 (4 / 21)) := tendsto_const_nhds
  have hl := hfour.mul (hL.mass r)
  have hr := ((htwo.mul (hcut.sub hlim)).add hP.scale).add herr
  refine le_of_tendsto_of_tendsto hl (by simpa only [add_zero] using hr) ?_
  filter_upwards [h, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
  obtain ⟨hx, hdiv, hLE, hL', hfib⟩ := hn
  have hcount := card_labelMembers_le_strip (leastPositive_mem hx) hx (by norm_num) hdiv _ hL' hfib
  have hnat : ((4 * 9 * (labelMembers (S n) ⌊(4 / 21 : ℝ) * n⌋₊ 9 r).card : ℕ) : ℝ) ≤
      (2 * (⌊(4 / 21 : ℝ) * n⌋₊ - L n : ℕ) + leastPositive (S n) + 4 * 9 : ℕ) :=
    by exact_mod_cast hcount
  push_cast [Nat.cast_sub hLE] at hnat
  have hE : (⌊(4 / 21 : ℝ) * n⌋₊ : ℝ) ≤ (4 / 21 : ℝ) * n := Nat.floor_le (by positivity)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  change 4 * ((9 * (labelMembers (S n) ⌊(4 / 21 : ℝ) * n⌋₊ 9 r).card : ℝ) / n) ≤
    2 * (4 / 21 - (L n : ℝ) / n) + (leastPositive (S n) : ℝ) / n + 36 / n
  rw [← mul_div_assoc]
  calc (4 * (9 * (labelMembers (S n) ⌊(4 / 21 : ℝ) * n⌋₊ 9 r).card) : ℝ) / n
      ≤ (2 * (4 / 21 * n - L n) + leastPositive (S n) + 36) / n :=
        (div_le_div_iff_of_pos_right hnR).mpr (by linarith)
    _ = _ := by field_simp

private def band5_nine_triples (i j : ZMod 9) : List (ZMod 9) :=
  [0, i, j].flatMap fun x => [0, i, j].flatMap fun y => [0, i, j].map fun z => x + y + z

private theorem wordSum_three_of_mem {A : Finset (ZMod 9)} {i j z : ZMod 9}
    (hA : A = {0, i, j}) (hz : z ∈ band5_nine_triples i j) : WordSum A 3 z := by
  obtain ⟨x, hx, y, hy, w, hw, rfl⟩ := by
    simpa only [band5_nine_triples, List.mem_flatMap, List.mem_map] using hz
  have hmem (q : ZMod 9) (hq : q ∈ [0, i, j]) : q ∈ A := by simpa [hA] using hq
  exact ⟨[x, y, w], by simp, by simp [hmem x hx, hmem y hy, hmem w hw], by simp [add_assoc]⟩

private theorem band5_nine_three_words :
    ∀ b i j r : ZMod 9, (b = 3 ∨ b = 6) → i ≠ 0 → j ≠ 0 → i ≠ j →
      r ∈ [0, i, j] → b - (r + r) ∉ band5_nine_triples i j →
      b ∈ band5_nine_triples i j ∧ (4 : ℕ) • r = b - (r + r) ∧
      ((r = i ∧ (((8 : ℕ) • j = b - (r + r) ∧ (3 : ℕ) • j = b) ∨
        (5 : ℕ) • j = b - (r + r) ∨ r + (3 : ℕ) • j = b - (r + r))) ∨
      (r = j ∧ (((8 : ℕ) • i = b - (r + r) ∧ (3 : ℕ) • i = b) ∨
        (5 : ℕ) • i = b - (r + r) ∨ r + (3 : ℕ) • i = b - (r + r)))) := by
  intro b i j r hb
  rcases hb with rfl | rfl
  · revert i j r
    decide +kernel
  · revert i j r
    decide +kernel

private theorem band5_nine_three_labels_le (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21)
    (hn : ∀ᶠ n : ℕ in U, 3 ∣ n) {r : ZMod 9}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 9 ∣ leastPositive (S n) ∧ ¬ 9 ∣ n ∧
      leastPositive (S n) / 9 <
        2 * (windowFiber (S n) (leastPositive (S n)) 9 ⌊(4 / 21 : ℝ) * n⌋₊ r).card ∧
      (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card = 3) :
    P (4 / 21) ≤ 1 / 42 := by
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
  have hrows := packingRows_of_profile hP hd ht ha (hrow.mono fun _ h => h.2.1) hL hA hb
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
  have hbound : μ 0 + μ q + μ r ≤ 9 / 42 := by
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
  linarith

/-- **Missing order 9 with a half-full fiber.** A shifted aperiodic threefold support at a
missing order 9 has at most three labels, and each label count gives the join bound. -/
theorem band5_nine_shifted_le (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21)
    (hn : ∀ᶠ n : ℕ in U, 3 ∣ n) {r : ZMod 9}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 9 ∣ leastPositive (S n) ∧ ¬ 9 ∣ n ∧
      leastPositive (S n) / 9 <
        2 * (windowFiber (S n) (leastPositive (S n)) 9 ⌊(4 / 21 : ℝ) * n⌋₊ r).card ∧
      Support 9 3 (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊)) :
    P (4 / 21) ≤ 1 / 42 := by
  rcases U.em fun n => (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2 with hsmall | hlarge
  · exact band5_nine_twoLabels_le hP ha hn ((hrow.and hsmall).mono fun _ h => ⟨h.1.2.1, h.1.2.2.1, h.2⟩)
  refine band5_nine_three_labels_le hP ha hn (r := r) ((hrow.and hlarge).mono fun _ h => ?_)
  have := h.1.2.2.2.2.card
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, by omega⟩

end Erdos361
