module

public import Erdos361.Exact.OuterLowData
import Erdos361.UpperBound.Outer.LowBands.Packing
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Order sixteen at the four low joins

An odd label exists by primitivity. Mixed words of length at most six
with this label leave at most three nonzero labels for target eight
and only one for the other targets divisible by four.
-/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

private theorem eight_words :
    ∀ x y : ZMod 16, 8 * x = 8 → y ≠ 0 →
      0 * x + 4 * y ≠ 8 → 2 * x + 2 * y ≠ 8 → 0 * x + 2 * y ≠ 8 →
      3 * x + 1 * y ≠ 8 → 1 * x + 1 * y ≠ 8 → 0 * x + 1 * y ≠ 8 →
      1 * x + 3 * y ≠ 8 → (y = x ∨ y = x + 8 ∨ y = -x) ∧ 8 * y = 8 := by
  decide

private theorem twelve_words :
    ∀ x y : ZMod 16, 8 * x = 8 → y ≠ 0 →
      0 * x + 4 * y ≠ 12 * x ∧ 0 * x + 2 * y ≠ 12 * x ∧
      4 * x + 2 * y ≠ 12 * x ∧ 0 * x + 6 * y ≠ 12 * x ∧
      2 * x + 2 * y ≠ 12 * x ∧ 4 * x + 1 * y ≠ 12 * x ∧
      1 * x + 3 * y ≠ 12 * x → y = x := by
  decide

variable {t : ℝ} {A : Finset (ZMod 16)} {b : ZMod 16} {μ : ZMod 16 → ℝ}

/-- A short word cannot meet the target when the zero tail starts at zero. -/
private theorem sixteen_short (ht : t < 1 / 6)
    (hr : PackingRows 16 A b t μ) (hw : ShiftedRows 16 A b t μ 0 0)
    {x y : ZMod 16} (hx : x ∈ A) (hy : y ∈ A) (i j : ℕ) (h : i + j ≤ 6) :
    (i : ZMod 16) * x + j * y ≠ b := by
  intro heq
  have hm : ∀ z ∈ List.replicate i x ++ List.replicate j y, z ∈ A := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rwa [List.eq_of_mem_replicate hz]
    · rwa [List.eq_of_mem_replicate hz]
  have hrow := hw _ hm (by rw [zero_add, List.sum_append, List.sum_replicate,
    List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul, heq])
  have hpos := List.sum_nonneg (l := (List.replicate i x ++ List.replicate j y).map μ)
    fun _ hz => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hz; exact hr.nonneg z
  rw [List.length_append, List.length_replicate, List.length_replicate] at hrow
  have hle : ((i + j : ℕ) : ℝ) ≤ 6 := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hle ((hr.nonneg 0).trans (hr.le 0))]

private theorem sixteen_mass (hr : PackingRows 16 A b t μ)
    (hw : ShiftedRows 16 A b t μ 0 0) (h₀ : (0 : ZMod 16) ∈ A)
    (m q : ℕ) (hm : 0 < m) (hc : (A.erase 0).card ≤ q)
    (htarget : ∀ y ∈ A.erase 0, (m : ZMod 16) * y = b) :
    ∑ y, μ y ≤ t + q * max 0 (t - 1 / m) := by
  have hμ (y : ZMod 16) (hy : y ∈ A.erase 0) : μ y ≤ max 0 (t - 1 / m) := by
    have hrow := hw (List.replicate m y) (fun z hz => by
      rw [List.eq_of_mem_replicate hz]
      exact (mem_erase.mp hy).2) (by rw [zero_add, List.sum_replicate, nsmul_eq_mul, htarget y hy])
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, List.length_replicate,
      add_zero] at hrow
    refine le_trans ?_ (le_max_right _ _)
    rw [le_sub_comm, div_le_iff₀ (Nat.cast_pos.mpr hm)]
    linarith
  rw [← sum_subset (subset_univ A) (fun y _ hy => hr.zero_of_notMem y hy), ← add_sum_erase _ _ h₀]
  refine add_le_add (hr.le 0) ((sum_le_sum hμ).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (le_max_left _ _)

/-- The zero tail excludes all order-sixteen profiles at the joins. -/
theorem outer_low_tops_sixteen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {k : ℕ} (D : OuterLowData U S P a t k)
    (ht : t = bandJoin k) (hd : ∀ᶠ n : ℕ in U, 16 ∣ leastPositive (S n) ∧ ¬ 16 ∣ n)
    (htail : LabelTail U S 16 0 0) : False := by
  have hk := D.hk
  have hk' := D.hk'
  have ht₀ : 0 ≤ t := by rw [ht]; unfold bandJoin bandBaseline; positivity
  have ht₆ : t < 1 / 6 := D.hu.trans_le (one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hk))
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 16 ⌊t * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 16
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U ht₀ 16
  have hr := packingRows_of_profile D.hP (by decide) ht₀ D.hs
    (hd.mono fun _ h => h.1) hL hA hb
  have hw := shiftedRows_of_labelTail D.hP (by decide) ht₀ hL hA hb le_rfl htail
  have hg := D.hg
  unfold OuterGcd at hg
  obtain ⟨n, hn, hAn, hbn, hmod, -, hmiss⟩ :=
    (hg.and (hA.and (hb.and (D.hdiv.and hd)))).exists
  have h₀ : (0 : ZMod 16) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  obtain ⟨z, hz, hodd⟩ : ∃ z ∈ prefixMembers (S n) ⌊t * n⌋₊, ¬ 2 ∣ z := by
    by_contra! hall
    have h : 2 ∣ (prefixMembers (S n) ⌊t * n⌋₊).gcd id := Finset.dvd_gcd hall
    rw [hn] at h
    omega
  let x : ZMod 16 := z
  have hx : x ∈ A := by
    rw [← hAn]
    exact natCast_mem_rowResidues (mem_prefixMembers.mp hz).2 (mem_prefixMembers.mp hz).1.2
  have hx₈ : 8 * x = 8 := by
    have h : x.val % 2 = 1 := by simp only [x, ZMod.val_natCast]; omega
    exact (by decide : ∀ r : ZMod 16, r.val % 2 = 1 → 8 * r = 8) x h
  have h₄ : 4 ∣ n := dvd_trans (by unfold outerLowMod; split_ifs <;> decide) hmod
  have hb' : b = 8 ∨ b = 12 * x := by
    have h : b.val = 4 ∨ b.val = 8 ∨ b.val = 12 := by
      rw [← hbn, ZMod.val_natCast]
      omega
    have hneq := sixteen_short ht₆ hr hw hx hx 4 0 (by decide)
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat] at hneq
    exact (by decide : ∀ r c : ZMod 16, 8 * r = 8 → 4 * r ≠ c →
      (c.val = 4 ∨ c.val = 8 ∨ c.val = 12) → c = 8 ∨ c = 12 * r) x b hx₈ hneq h
  have hsum := sum_labelMass D.hP.toIsProfile hL
  have hm := D.hm
  rcases hb' with rfl | rfl
  · have hlabels (y : ZMod 16) (hy : y ∈ A.erase 0) :
        (y = x ∨ y = x + 8 ∨ y = -x) ∧ 8 * y = 8 := by
      have h := sixteen_short ht₆ hr hw hx (mem_erase.mp hy).2
      exact eight_words x y hx₈ (mem_erase.mp hy).1 (h 0 4 (by decide)) (h 2 2 (by decide))
        (h 0 2 (by decide)) (h 3 1 (by decide)) (h 1 1 (by decide)) (h 0 1 (by decide))
        (h 1 3 (by decide))
    have hc : (A.erase 0).card ≤ 3 := by
      have hsub : A.erase 0 ⊆ {x, x + 8, -x} := by
        intro y hy
        simpa only [mem_insert, mem_singleton] using (hlabels y hy).1
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right card_le_two 1))
    have hbound := sixteen_mass hr hw h₀ 8 3 (by decide) hc fun y hy => (hlabels y hy).2
    rw [hsum] at hbound
    interval_cases k <;> norm_num [ht, bandJoin, bandBaseline] at hbound hm <;> linarith
  · have hlabels (y : ZMod 16) (hy : y ∈ A.erase 0) : y = x := by
      have h := sixteen_short ht₆ hr hw hx (mem_erase.mp hy).2
      exact twelve_words x y hx₈ (mem_erase.mp hy).1 ⟨h 0 4 (by decide), h 0 2 (by decide),
        h 4 2 (by decide), h 0 6 (by decide), h 2 2 (by decide), h 4 1 (by decide),
        h 1 3 (by decide)⟩
    have hc : (A.erase 0).card ≤ 1 :=
      (card_le_card (show A.erase 0 ⊆ {x} from fun y hy => mem_singleton.mpr (hlabels y hy))).trans
        (card_singleton _).le
    have hbound := sixteen_mass hr hw h₀ 12 1 (by decide) hc fun y hy => by rw [hlabels y hy]; rfl
    rw [hsum] at hbound
    interval_cases k <;> norm_num [ht, bandJoin, bandBaseline] at hbound hm <;> linarith

end Erdos361.Reciprocal
