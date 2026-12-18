module

public import Erdos361.Certificates.T6Dense.Checker
public import Erdos361.Certificates.Dense.Sound
import Mathlib.Tactic.Linarith

/-! # Soundness of the cutoff-dependent dense support certificate -/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

/-- A target word over the permitted labels pays the conductor height. -/
theorem target_word_le {d b : ℕ} {E : Finset ℕ} {w : ℕ → ℝ}
    (hw : WidthsHold d b E w) {word : List ℕ}
    (hsub : ∀ r ∈ word, r ∈ wordLabels d E) (hword : word.sum % d = b) :
    ((1 - conductor d : ℚ) : ℝ) ≤ (word.map w).sum := by
  have hcount := hw.2.1 (fun r => word.count r) (by
    rw [← hword]
    congr 1
    rw [Finset.sum_list_count_of_subset word (wordLabels d E)
      fun r hr => hsub r (by simpa using hr)]
    simp only [smul_eq_mul])
  rwa [← sum_map_eq_sum_count hsub] at hcount

open Dense.Kernel in
/-- The dual certificate supplies the required width lower bound at every checked cutoff. -/
theorem certOK_sound {d b : ℕ} {height : NQ} (hheight : height.val = 1 - conductor d)
    {objectives : List Objective} {c : Cert} (hc : certOK d b height objectives c = true)
    {E : Finset ℕ} (hE : E.sort (· ≤ ·) = c.support) (hex : ¬Exceptional d E)
    {w : ℕ → ℝ} (hw : WidthsHold d b E w) {o : Objective} (ho : o ∈ objectives) :
    ((E.card : ℝ) + 1) * o.cutoff.val ≤ o.budget.val + ∑ r ∈ E, w r := by
  classical
  rw [certOK, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with he | ⟨hwords, hobjectives⟩
  · exact absurd (exceptional_of_sort (hE ▸ he)) hex
  simp only [wordsOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, mem_iff] at hwords
  obtain ⟨⟨hscale, hwords⟩, hloads⟩ := hwords
  have hineq := List.all_eq_true.mp hobjectives o ho
  rw [← hE] at hwords hloads hineq
  set L := wordLabels d E
  set ls := labels d (E.sort (· ≤ ·))
  have hls : ls.toFinset = L := labels_toFinset d E
  have hfloor := hw.1
  have hlate := hw.2.2
  have hsub : ∀ p ∈ c.words, ∀ r ∈ p.1, r ∈ L := fun p hp r hr => by
    rw [← hls, List.mem_toFinset]
    exact (hwords p hp).1 r hr
  have hT : ∀ p ∈ c.words, ((1 - conductor d : ℚ) : ℝ) ≤ (p.1.map w).sum := fun p hp =>
    target_word_le hw (hsub p hp) (sum_eq p.1 ▸ Nat.eq_of_beq_eq_true (hwords p hp).2)
  have hload : ∀ r ∈ L, (load r c.words : ℝ) ≤ c.scale := fun r hr => by
    have hr' : r ∈ E.sort (· ≤ ·) := by
      rw [← hls, List.mem_toFinset] at hr
      exact labels_subset d E hr
    exact_mod_cast hloads r hr'
  have hlp := words_le_excess (lo := fun r => (Dense.floorWidth d b r : ℝ)) hfloor hsub hT hload
  rw [NQ.le_iff, NQ.val_add, NQ.val_add, NQ.val_nsmul, NQ.val_nsmul, NQ.val_nsmul,
    NQ.val_add, NQ.val_add, val_lateWidth, hheight, Nat.mul_eq, Finset.length_sort] at hineq
  have hR := (Rat.cast_le (K := ℝ)).mpr hineq
  push_cast at hR
  rw [cast_wordFloors, cast_floorSum, cast_weight, ← List.sum_toFinset _ (labels_nodup d E),
    hls] at hR
  rw [sum_mul_sub, Finset.sum_sub_distrib] at hlp
  have hsplit : ((if lateEleven d (E.sort (· ≤ ·)) = true then 4 / 63 - conductor 22 else 0 : ℚ)
      : ℝ) + ∑ r ∈ L, w r ≤ ∑ r ∈ E, w r := by
    by_cases hl : LateEleven d E
    · rw [ite_eq_left (lateEleven_sort.mpr hl)]
      have h11 : 11 ∈ E := by
        obtain ⟨-, hE | hE | hE | hE⟩ := hl <;> simp [hE]
      rw [show L = E.erase 11 by simp [L, wordLabels, hl], ← Finset.add_sum_erase _ _ h11]
      linarith [hlate hl]
    · rw [ite_eq_right (mt lateEleven_sort.mp hl), show L = E by simp [L, wordLabels, hl]]
      simp
  have hscale' : (0 : ℝ) < c.scale := by exact_mod_cast hscale
  have hsplit' := mul_le_mul_of_nonneg_left hsplit hscale'.le
  rw [show wordLabels d E = L from rfl, Rat.cast_sub, Rat.cast_one] at hlp
  apply le_of_mul_le_mul_left _ hscale'
  linarith

/-- Certificates at levels with the same supports as a checked census cover every
admissible nonexceptional support at the given objectives. -/
theorem objectives_of_levels {d b : ℕ} {height : NQ} (hheight : height.val = 1 - conductor d)
    {objectives : List Objective} (L : ℕ → List Cert)
    (h0 : (L 0).map Cert.support = [[]])
    (hgrow : ∀ k, Dense.Kernel.grow d b ((L k).map Cert.support) = (L (k + 1)).map Cert.support)
    (hok : ∀ k, (L k).all (certOK d b height objectives) = true)
    {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 d) (hadm : Admissible d b E)
    (hex : ¬Exceptional d E) {w : ℕ → ℝ} (hw : WidthsHold d b E w)
    {o : Objective} (ho : o ∈ objectives) :
    ((E.card : ℝ) + 1) * o.cutoff.val ≤ o.budget.val + ∑ r ∈ E, w r := by
  classical
  have hmem := mem_levels (fun k => (L k).map Cert.support) h0 hgrow (E.sort (· ≤ ·))
    (sort_pairwise E)
    (fun x hx => Finset.mem_Ioo.mp (hE (Finset.mem_sort _ |>.mp hx)))
    (fun x hx y hy z hz => hadm x (by simpa [Finset.mem_sort] using hx)
      y (by simpa [Finset.mem_sort] using hy) z (by simpa [Finset.mem_sort] using hz))
  obtain ⟨c, hc, hsupp⟩ := List.mem_map.mp hmem
  exact certOK_sound hheight (List.all_eq_true.mp (hok _) c hc) hsupp.symm hex hw ho

end Erdos361.Certificates.T6Dense
