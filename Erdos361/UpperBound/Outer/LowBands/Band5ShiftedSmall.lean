module

public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.SpanDense
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Small shifted quotients at the band-five join

At order 8 missing the target, the shifted omission forces the majority label to be zero.
Every occupied nonzero label reaches the target in four copies. At order 9 missing the
target, two occupied labels are bounded by the zero-class conductor and the absent double
of the nonzero label.
-/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

/-- Shifted omission of target four at order eight forces the majority label to be zero,
and four copies of every nonzero label reach the target. -/
theorem band5_eight_shifted_labels {A : Finset (ZMod 8)} {r : ZMod 8} (hr : r ∈ A)
    (hmiss : ¬ WordSum A 3 (4 - (r + r))) : r = 0 ∧
      ∀ c ∈ A, c ≠ 0 → (4 : ℕ) • c = 4 := by
  have hr0 : r = 0 := by
    rcases (by decide : ∀ r : ZMod 8, r = 0 ∨ 4 - (r + r) = 0 ∨
        4 - (r + r) = r ∨ 4 - (r + r) = r + r) r with h | h | h | h
    · exact h
    · exact False.elim (hmiss ⟨[], by simp, by simp, by simp [h]⟩)
    · exact False.elim (hmiss ⟨[r], by simp, by simp [hr], by simp [h]⟩)
    · exact False.elim (hmiss ⟨[r, r], by simp, by simp [hr], by simp [h]⟩)
  refine ⟨hr0, ?_⟩
  subst r
  simp only [add_zero, sub_zero] at hmiss
  intro c hc hc0
  rcases (by decide : ∀ c : ZMod 8, c ≠ 0 → (4 : ℕ) • c = 4 ∨ c = 4 ∨ c + c = 4) c hc0 with
    h | h | h
  · exact h
  · exact False.elim (hmiss ⟨[c], by simp, by simp [hc], by simpa using h⟩)
  · exact False.elim (hmiss ⟨[c, c], by simp, by simp [hc], by simpa using h⟩)

private theorem band5_eight_cap {A : Finset (ZMod 8)} {r : ZMod 8} {μ : ZMod 8 → ℝ}
    (hS : Support 8 3 A) (hr : r ∈ A) (hmiss : ¬ WordSum A 3 (4 - (r + r)))
    (hrows : PackingRows 8 A 4 (4 / 21) μ)
    (hshift : ShiftedRows 8 A 4 (4 / 21) μ (r + r) (2 * (4 / 21))) :
    ∑ c, μ c ≤ 4 / 21 := by
  obtain ⟨rfl, hfour⟩ := band5_eight_shifted_labels hr hmiss
  simp only [add_zero] at hshift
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
  rw [hsum]
  rcases (A.erase 0).eq_empty_or_nonempty with he | ⟨c, hc⟩
  · simpa [he] using hrows.le 0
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
  linarith

/-- **Missing order 8 with a half-full fiber.** If the threefold support at order 8 is
aperiodic, the profile at the join is at most `1/42`. -/
theorem band5_eight_shifted_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21) (hn : ∀ᶠ n : ℕ in U, 4 ∣ n)
    {r : ZMod 8}
    (hrow : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 8 ∣ leastPositive (S n) ∧ ¬ 8 ∣ n ∧
      leastPositive (S n) / 8 <
        2 * (windowFiber (S n) (leastPositive (S n)) 8 ⌊(4 / 21 : ℝ) * n⌋₊ r).card ∧
      Support 8 3 (rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊)) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  have hfib := hrow.mono fun _ h => And.intro h.1 (And.intro h.2.1 h.2.2.2.1)
  have hmiss := eventually_not_wordSum_of_halfFull hP ht (by norm_num) (k := 3) (by norm_num) hfib
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 8 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 8
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := (hn.and hrow).mono fun n h => by
    rw [← ZMod.natCast_mod]
    have : n % 8 = 4 := by have := h.1; have := h.2.2.2.1; omega
    rw [this]
    norm_num
  obtain ⟨n, ⟨-, -, -, hcard, hs⟩, hm, hAn, hbₙ⟩ := (hrow.and (hmiss.and (hA.and hb))).exists
  rw [hAn] at hs
  rw [hAn, hbₙ] at hm
  have hr : r ∈ A := hAn ▸ mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by omega)
  have hrows := packingRows_of_profile hP (by norm_num) ht ha (hrow.mono fun _ h => h.2.1) hL hA hb
  have hshift := shiftedRows_of_labelTail hP (by norm_num) ht hL hA hb (by norm_num)
    (halfFull_labelTail (by norm_num) ht hfib)
  have hsum := band5_eight_cap hs hr hm hrows hshift
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  push_cast at hsum
  linarith

private theorem band5_nine_twoLabels_cap {A : Finset (ZMod 9)} {b c : ZMod 9} {μ : ZMod 9 → ℝ}
    (hrows : PackingRows 9 A b (4 / 21) μ) (hA : A ⊆ {0, c}) (hc0 : c ≠ 0)
    (hb : b = 3 ∨ b = 6) : ∑ r, μ r ≤ 9 / 42 := by
  rw [sum_eq_of_twoLabels hrows hA hc0]
  have hμ0 := hrows.le 0
  by_cases hcA : c ∈ A
  swap
  · rw [hrows.zero_of_notMem c hcA]
    linarith
  -- The double of the nonzero label is absent.
  have hcc : c + c ∉ A := by
    intro hin
    rcases Finset.mem_insert.mp (hA hin) with h | h
    · exact hc0 ((by decide : ∀ y : ZMod 9, y + y = 0 → y = 0) c h)
    · exact hc0 (by simpa using Finset.mem_singleton.mp h)
  have hcsparse := hrows.closure [c, c] (by simp [hcA]) (by simpa using hcc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at hcsparse
  push_cast at hcsparse
  by_cases hdense : 4 / 21 < 2 * μ 0
  swap
  · linarith
  -- Up to six copies of the nonzero label reach the target beside the dense zero class.
  obtain ⟨⟨m, hm7⟩, hm, hmb⟩ := (by decide : ∀ y z : ZMod 9, y ≠ 0 → z = 3 ∨ z = 6 →
      ∃ m : Fin 7, 1 ≤ m.val ∧ (m.val : ℕ) • y = z) c b hc0 hb
  have hword := hrows.zero hdense (List.replicate m c) (fun y hy => by
    rw [List.eq_of_mem_replicate hy]
    exact hcA) (by rw [List.sum_replicate, hmb])
  simp only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul] at hword
  have hc := hrows.nonneg c
  change 1 ≤ m at hm
  interval_cases m <;> norm_num at hword <;> linarith

/-- **Missing order 9 with at most two labels.** On targets divisible by 3, a missing order
9 dividing the least positive member with at most two labels gives the join bound. -/
theorem band5_nine_twoLabels_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21) (hn : ∀ᶠ n : ℕ in U, 3 ∣ n)
    (hrow : ∀ᶠ n : ℕ in U, 9 ∣ leastPositive (S n) ∧ ¬ 9 ∣ n ∧
      (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2) :
    P (4 / 21) ≤ 1 / 42 := by
  classical
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 9
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 9
  obtain ⟨n, ⟨-, hn9, hm⟩, hn3, hAn, hbn⟩ := (hrow.and (hn.and (hA.and hb))).exists
  rw [hAn] at hm
  have h0 : 0 ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  obtain ⟨c, hc, hc0⟩ : ∃ c : ZMod 9, A ⊆ {0, c} ∧ c ≠ 0 := by
    by_cases hex : ∃ c ∈ A, c ≠ 0
    · obtain ⟨c, hcA, hc0⟩ := hex
      have heq : ({0, c} : Finset (ZMod 9)) = A := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hcA))
        (by rw [Finset.card_pair (Ne.symm hc0)]; exact hm)
      exact ⟨c, heq.ge, hc0⟩
    · push Not at hex
      exact ⟨1, fun c hc => by simp [hex c hc], by decide⟩
  have hb36 : b = 3 ∨ b = 6 := by
    rw [← hbn, ← ZMod.natCast_mod]
    have : n % 9 = 3 ∨ n % 9 = 6 := by omega
    rcases this with h | h <;> rw [h] <;> simp
  have hrows := packingRows_of_profile hP (by norm_num) ht ha (hrow.mono fun _ h => h.1) hL hA hb
  have hsum := band5_nine_twoLabels_cap hrows hc hc0 hb36
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  push_cast at hsum
  linarith

/-- **Shifted quotient 6.** The quotient has two labels, `0` and the projected majority
label. The zero label is sparse. More than a quarter of the cutoff in the other label would
make it dense in its own span and give a six-copy interval reaching the target. -/
theorem band5_six_shifted_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21) (hn : ∀ᶠ n : ℕ in U, 6 ∣ n)
    {r : ZMod 6}
    (hrow : ∀ᶠ n : ℕ in U, 6 ∣ leastPositive (S n) ∧
      r ∈ rowResidues (S n) 6 ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      Support 6 3 (rowResidues (S n) 6 ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) 6 ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod 6) - (r + r))) :
    P (4 / 21) ≤ 1 / 42 := by
  have ht : (0 : ℝ) ≤ 4 / 21 := by norm_num
  have hd : 0 < (6 : ℕ) := by norm_num
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 6 ⌊(4 / 21 : ℝ) * n⌋₊
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht 6
  have hb := hn.mono fun n h => (ZMod.natCast_eq_zero_iff n 6).mpr h
  obtain ⟨n, ⟨-, hr, hS, hW⟩, hAn, hbn⟩ := (hrow.and (hA.and hb)).exists
  rw [hAn] at hr hS hW
  rw [hbn, zero_sub] at hW
  have hrr0 : r + r ≠ 0 := fun h => hW ⟨[], by simp, by simp, by simp [h]⟩
  have hr0 : r ≠ 0 := fun h => hrr0 (by rw [h, add_zero])
  have hsub : A ⊆ {0, r} := by
    have heq : ({0, r} : Finset (ZMod 6)) = A := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hS.zero_mem (Finset.singleton_subset_iff.mpr hr)) (by
        rw [Finset.card_pair (Ne.symm hr0)]
        have := hS.card
        omega)
    exact heq.ge
  have hdiv := hrow.mono fun _ h => h.1
  have hrows := packingRows_of_profile hP hd ht ha hdiv hL hA hb
  have hsum := (sum_labelMass hP.toIsProfile hL).symm.trans (sum_eq_of_twoLabels hrows hsub hr0)
  -- The empty word reaches the target beside a dense zero label.
  have h0 : 2 * μ 0 ≤ 4 / 21 := by
    by_contra! h
    have hz := hrows.zero h [] (by simp) (by simp)
    norm_num at hz
    linarith
  -- The absent double bounds the span of the other label by half the cutoff.
  have hrμ : 4 * μ r ≤ 4 / 21 := by
    by_contra! hdense
    have hμ : 0 < μ r := by linarith
    have hκ : labelCostScale (4 / 21) μ lam r = lam r := ite_eq_left hμ
    have hrr : r + r ∉ A := by
      intro hin
      rcases Finset.mem_insert.mp (hsub hin) with h | h
      · exact hrr0 h
      · exact hr0 (by simpa using Finset.mem_singleton.mp h)
    have hclos := closure_cost_le hP hd ht hL hA ![r, r]
      (fun i => by fin_cases i <;> exact hr) (by simpa [Fin.sum_univ_two] using hrr)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hκ] at hclos
    obtain ⟨hpack, -⟩ := labelPacking hd hP ht hL hμ
    have htail := spanDense_labelTail hP hd ht hdiv hL hμ (by linarith) (h := 6) (by norm_num)
      (by norm_num; linarith : a < (6 : ℕ) * μ r) (δ := 1 / 100) (by norm_num)
    rw [hκ] at htail
    have hC : 0 ≤ ((6 : ℝ) - 2) * lam r + 2 * (4 / 21 - μ r) + 1 / 100 := by
      linarith [hrows.le r]
    have htarget : (6 : ℕ) • r = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hfill := shiftedRows_of_labelTail hP hd ht hL hA hb hC htail [] (by simp)
      (by simpa only [List.sum_nil, add_zero] using htarget)
    norm_num at hfill
    linarith
  push_cast at hsum
  linarith

end Erdos361
