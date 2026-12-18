module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Enumeration
import Mathlib.Tactic.NormNum

/-!
# Soundness of the band-five matching checker

The box cap, each pure cap, and each absent-sum pair are consequences of the
packing rows. The check combines these bounds over disjoint labels.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top

open Erdos361 Kernel

variable {d b : ℕ} [NeZero d] {A : Finset (ZMod d)} {μ : ZMod d → ℝ}

/-- The mass of a label in units of `1/4410`. -/
private def mass (μ : ZMod d → ℝ) (r : ℕ) : ℝ :=
  4410 * μ (r : ZMod d)

omit [NeZero d] in
private theorem mass_le_box (hrows : PackingRows d A b (4 / 21) μ) (r : ℕ) :
    mass μ r ≤ 840 := by
  unfold mass
  linarith [hrows.le (r : ZMod d)]

private theorem mem_reversedLabels (h0 : 0 ∈ A) {r : ℕ} (hr : r < d) :
    (r : ZMod d) ∈ A ↔ r ∈ 0 :: (labelList A).reverse := by
  rw [mem_iff_val h0, ZMod.val_cast_of_lt hr]
  simp

private theorem cast_mem_reversedLabels (h0 : 0 ∈ A) {r : ℕ}
    (hr : r ∈ 0 :: (labelList A).reverse) : (r : ZMod d) ∈ A :=
  (cast_mem h0 (by simpa using hr)).1

/-- The first missing multiple of a label gives its rounded span cap. -/
private theorem mass_le_spanCap (hrows : PackingRows d A b (4 / 21) μ) (h0 : 0 ∈ A)
    {r : ℕ} (hr : r ∈ 0 :: (labelList A).reverse) :
    mass μ r ≤ spanCap d (0 :: (labelList A).reverse) r := by
  unfold spanCap
  split
  · exact mass_le_box hrows r
  · rename_i h hh
    have hmem := List.mem_of_find?_eq_some hh
    have hmiss := List.find?_some hh
    have hh0 : 0 < h := by simp at hmem; omega
    have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hmiss' : h • (r : ZMod d) ∉ A := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← ZMod.natCast_mod (h * r) d,
        mem_reversedLabels h0 (Nat.mod_lt _ hd)]
      simpa using hmiss
    have hs := hrows.closure (List.replicate h (r : ZMod d))
      (fun a ha => List.eq_of_mem_replicate ha ▸ cast_mem_reversedLabels h0 hr)
      (by simpa [List.sum_replicate] using hmiss')
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, List.length_replicate] at hs
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hh0 : (0 : ℝ) < h)
    have hdiv : (h : ℝ) * (↑(840 / h : ℕ) : ℝ) ≤ 840 := by
      exact_mod_cast (Nat.mul_div_le 840 h)
    rw [Nat.cast_sub (Nat.div_le_self 840 h)]
    unfold mass
    norm_num
    nlinarith

omit [NeZero d] in
/-- The first pure word hitting the target gives its rounded dense-label cap. -/
private theorem mass_le_hitCap (hrows : PackingRows d A b (4 / 21) μ) (r : ℕ) :
    mass μ r ≤ hitCap d b r := by
  unfold hitCap
  split
  · exact mass_le_box hrows r
  · rename_i h hh
    have hmem := List.mem_of_find?_eq_some hh
    have hhit := List.find?_some hh
    have h3 := (List.mem_range'_1.mp hmem).1
    have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    have hhit' : h • (r : ZMod d) = (b : ZMod d) := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← ZMod.natCast_mod (h * r) d,
        Nat.eq_of_beq_eq_true hhit]
    by_cases hs : mass μ r ≤ 420
    · exact hs.trans (by exact_mod_cast (le_max_left 420 (840 - 4410 / h)))
    · have hlev := hrows.lev (r : ZMod d) (by unfold mass at hs; linarith) h h3 []
        (by simp) (by simpa using hhit')
      simp at hlev
      have hdivNat := Nat.mul_div_le 4410 h
      have hmax : (↑(840 - 4410 / h : ℕ) : ℝ) ≤ ↑(max 420 (840 - 4410 / h)) := by
        exact_mod_cast (le_max_right 420 (840 - 4410 / h))
      refine le_trans ?_ hmax
      apply le_of_mul_le_mul_left _ hh0
      have hdiv : (h : ℝ) * (↑(4410 / h : ℕ) : ℝ) ≤ 4410 := by exact_mod_cast hdivNat
      have hsub : (840 : ℝ) ≤ (↑(840 - 4410 / h : ℕ) : ℝ) + (↑(4410 / h : ℕ) : ℝ) := by
        exact_mod_cast (show 840 ≤ 840 - 4410 / h + 4410 / h by omega)
      have hmul := mul_le_mul_of_nonneg_left hsub hh0.le
      unfold mass
      nlinarith

/-- Two occupied labels with unoccupied sum cost at most one label together. -/
private theorem mass_add_le_pair (hrows : PackingRows d A b (4 / 21) μ) (h0 : 0 ∈ A)
    {r s : ℕ} (hr : r ∈ 0 :: (labelList A).reverse) (hs : s ∈ 0 :: (labelList A).reverse)
    (hmiss : (!((0 :: (labelList A).reverse).contains ((r + s) % d))) = true) :
    mass μ r + mass μ s ≤ 840 := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hf : (r : ZMod d) + (s : ZMod d) ∉ A := by
    rw [← Nat.cast_add, ← ZMod.natCast_mod (r + s) d, mem_reversedLabels h0 (Nat.mod_lt _ hd)]
    simpa using hmiss
  have hc := hrows.closure [r, s] (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact cast_mem_reversedLabels h0 hr
    · exact cast_mem_reversedLabels h0 hs) (by simpa using hf)
  simp at hc
  unfold mass
  linarith

/-- The rounded individual caps bound the mass of their list of labels. -/
private theorem list_sum_le_caps {C : List (ℕ × ℕ)} {m : ℕ → ℝ}
    (hc : ∀ p ∈ C, m p.1 ≤ p.2) :
    (C.map fun p => m p.1).sum ≤ (↑((C.map Prod.snd).sum) : ℝ) := by
  push_cast
  rw [List.map_map]
  exact List.sum_le_sum hc

omit [NeZero d] in
/-- The search bounds the sum by covering the list with individual labels and disjoint pairs. -/
private theorem pairsOK_sound {labels : List ℕ} {C : List (ℕ × ℕ)}
    {budget fuel : ℕ} {m : ℕ → ℝ}
    (hc : ∀ p ∈ C, p.1 ∈ labels ∧ m p.1 ≤ p.2)
    (hp : ∀ r ∈ labels, ∀ s ∈ labels, (!labels.contains ((r + s) % d)) = true →
      m r + m s ≤ 840)
    (h : pairsOK d labels fuel C budget = true) :
    (C.map fun p => m p.1).sum ≤ budget := by
  induction fuel generalizing C budget with
  | zero =>
    cases C with
    | nil => simp
    | cons p C =>
      exact (list_sum_le_caps fun p hp => (hc p hp).2).trans (by exact_mod_cast Nat.ble_eq.mp h)
  | succ fuel ih =>
    rcases C with _ | ⟨⟨r, cap⟩, C⟩
    · simp
    rw [pairsOK, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact (list_sum_le_caps fun p hp => (hc p hp).2).trans
        (by exact_mod_cast Nat.ble_eq.mp h)
    · obtain ⟨hcap, hrest⟩ := Bool.and_eq_true_iff.mp h
      have hcap := Nat.ble_eq.mp hcap
      have hu := ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) hrest
      rw [Nat.cast_sub hcap] at hu
      have hm := (hc (r, cap) List.mem_cons_self).2
      simp only [List.map_cons, List.sum_cons]
      linarith
    · obtain ⟨hbudget, hrest⟩ := Bool.and_eq_true_iff.mp h
      have hbudget := Nat.ble_eq.mp hbudget
      obtain ⟨p, hpC, hgood⟩ := List.any_eq_true.mp hrest
      simp only [Bool.and_eq_true] at hgood
      have hu := ih (fun q hq => hc q (List.mem_cons_of_mem _ (List.mem_of_mem_erase hq))) hgood.2
      rw [Nat.cast_sub hbudget] at hu
      norm_num at hu
      have hsum' := ((List.perm_cons_erase hpC).map (fun q : ℕ × ℕ => m q.1)).sum_eq
      simp only [List.map_cons, List.sum_cons] at hsum' ⊢
      rw [hsum']
      have hpair := hp r (hc (r, cap) List.mem_cons_self).1 p.1
        (hc p (List.mem_cons_of_mem _ hpC)).1 hgood.1.1
      linarith

/-- The support's doubled residues are represented by the doubled natural labels. -/
private theorem card_image_double_le (h0 : 0 ∈ A) :
    (A.image (fun r => r + r)).card ≤
      (((0 :: (labelList A).reverse).map fun r => (r + r) % d).eraseDups.length) := by
  classical
  let L := 0 :: (labelList A).reverse
  have hA : A = L.toFinset.image (Nat.cast : ℕ → ZMod d) := by
    ext r
    constructor
    · intro hr
      exact Finset.mem_image.mpr ⟨r.val, List.mem_toFinset.mpr (by
        have := (mem_iff_val h0 r).mp hr
        simpa [L] using this), ZMod.natCast_zmod_val r⟩
    · intro hr
      obtain ⟨a, ha, har⟩ := Finset.mem_image.mp hr
      rw [← har]
      exact cast_mem_reversedLabels h0 (List.mem_toFinset.mp ha)
  let D := L.map fun r => (r + r) % d
  have hD : A.image (fun r => r + r) = D.toFinset.image (Nat.cast : ℕ → ZMod d) := by
    have hlabels : D.toFinset = L.toFinset.image (fun r => (r + r) % d) := by
      ext r
      simp [D, Finset.mem_image, List.mem_map]
    rw [hA, hlabels, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun _ _ => by simp [ZMod.natCast_mod]
  rw [hD]
  refine Finset.card_image_le.trans ?_
  change D.toFinset.card ≤ D.eraseDups.length
  have hdup : D.eraseDups.toFinset = D.toFinset := by
    ext r
    simp
  exact hdup ▸ List.toFinset_card_le D.eraseDups

/-- A passing order and target gives the mass cap or the exceptional projection. -/
theorem topCap_of_check (hd : 8 ≤ d) (h : check d b (List.range' 1 (d - 1)) = true)
    (hA : Support d 5 A) (hmiss : ¬ WordSum A 5 (b : ZMod d))
    (hrows : PackingRows d A b (4 / 21) μ) :
    (∑ r, μ r ≤ d * (1 / 42)) ∨ (d = 44 ∧ b = 4 ∧ (A.image (fun r => r + r)).card ≤ 5) := by
  classical
  have hok := supportOK_of_check hd hA hmiss h
  rw [supportOK, Bool.or_eq_true] at hok
  rcases hok with hbox | hrest
  · left
    have hbound := Nat.ble_eq.mp hbox
    have hlen := labelList_length hA.zero_mem
    have hn : 8 * A.card ≤ d := by simp only [List.length_reverse] at hbound; omega
    rw [← Finset.sum_subset (Finset.subset_univ A) (fun r _ hr => hrows.zero_of_notMem r hr)]
    have := Finset.sum_le_sum (s := A) (fun r _ => hrows.le r)
    simp only [Finset.sum_const, nsmul_eq_mul] at this
    have hnR : 8 * (A.card : ℝ) ≤ d := by exact_mod_cast hn
    linarith
  · simp only [Bool.or_eq_true] at hrest
    rcases hrest with (hp | hperiodic) | he
    · left
      let L := 0 :: (labelList A).reverse
      have hsum := pairsOK_sound (m := mass μ)
        (fun p hp => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
          refine ⟨hr, ?_⟩
          simp only [labelCap, Nat.cast_min]
          exact le_min (mass_le_spanCap hrows hA.zero_mem hr) (mass_le_hitCap hrows r))
        (fun r hr s hs => mass_add_le_pair hrows hA.zero_mem hr hs) hp
      simp only [List.map_map, Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] at hsum
      change (L.map (mass μ)).sum ≤ _ at hsum
      have hn : L.Nodup := List.nodup_cons.mpr
        ⟨by simp [mem_labelList], List.nodup_reverse.mpr (labelList_pairwise A).nodup⟩
      rw [← List.sum_toFinset _ hn, show L.toFinset = (0 :: labelList A).toFinset by simp [L]] at hsum
      change (∑ r ∈ (0 :: labelList A).toFinset, 4410 * μ (r : ZMod d)) ≤ _ at hsum
      rw [← Finset.mul_sum, ← sum_univ_eq hA.zero_mem hrows.zero_of_notMem] at hsum
      linarith
    · rw [aperiodic_reach hA] at hperiodic
      contradiction
    · right
      simp only [exceptionOK, Bool.and_eq_true] at he
      exact ⟨Nat.eq_of_beq_eq_true he.1.1.1, Nat.eq_of_beq_eq_true he.1.1.2,
        (card_image_double_le hA.zero_mem).trans (Nat.ble_eq.mp he.2)⟩

end Erdos361.Certificates.LowBandsDense.Band5Top
