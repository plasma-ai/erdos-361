module

public import Erdos361.Certificates.LowBandsDense.Band5Top.Checker
public import Erdos361.Certificates.LowBandsDense.TreeSound
import Mathlib.Tactic.NormNum

/-! # Band-five order-33 top support check

The existing box and matching tests cover the ordinary cases. Any remaining support
projects to at most three labels modulo eleven.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsDense.Band5Top33

open Erdos361 Kernel
open Band5Top (Sums emptySums adjoin spanCap hitCap labelCap pairsOK)

def projectionOK (d b : ℕ) (E : List ℕ) : Bool :=
  Nat.beq d 33 && Nat.beq b 3 &&
    Nat.ble (((0 :: E).map fun r => r % 11).eraseDups.length) 3

/-- A support passes by a box bound, matching, periodicity, or the order-eleven projection. -/
def supportOK (d b : ℕ) (E : List ℕ) (sumMask : ℕ) : Bool :=
  Nat.ble (8 * (E.length + 1)) d ||
  let A := 0 :: E
  let C := A.map fun r => (r, labelCap d b A r)
  pairsOK d A A.length C (105 * d) || !aperiodic d sumMask || projectionOK d b E

/-- Check a support and its extensions by labels at least `next`, up to `fuel` more labels. -/
def visit (d b : ℕ) (next : ℕ) (E : List ℕ) (R : Sums) : ℕ → Bool
  | 0 => cond (R.five.testBit b) true (supportOK d b E R.five)
  | fuel + 1 =>
    cond (R.five.testBit b) true <|
      supportOK d b E R.five &&
        (List.range' next (d - next)).all fun r =>
          visit d b (r + 1) (r :: E) (adjoin d r R) fuel

/-- Check the subtrees whose first labels are in a list of roots. -/
def check (d b : ℕ) (roots : List ℕ) : Bool :=
  roots.all fun r => visit d b (r + 1) [r] (adjoin d r emptySums) ((d - 2) / 5 - 1)

/-- Join checks of consecutive ranges of roots. -/
theorem check_range_append {d b start first second : ℕ}
    (hfirst : check d b (List.range' start first) = true)
    (hsecond : check d b (List.range' (start + first) second) = true) :
    check d b (List.range' start (first + second)) = true := by
  have hcat : List.range' start first ++ List.range' (start + first) second =
      List.range' start (first + second) := List.range'_append_1
  rw [← hcat, check, List.all_append, Bool.and_eq_true]
  exact ⟨hfirst, hsecond⟩

variable {d b : ℕ} [NeZero d]

/-- Adjoining a label adds the words formed by prefixing it to a shorter word. -/
private theorem reach_cons {E : List ℕ} {r : ℕ} (hr : r < d) (hE : ∀ a ∈ E, a < d) (k : ℕ) :
    reach d (r :: E) (k + 1) = reach d E (k + 1) ||| rotate d (reach d (r :: E) k) r := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hR : ∀ a ∈ r :: E, a < d := by simpa using And.intro hr hE
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, testBit_rotate (low_reach hd _ _) hr]
  by_cases hj : j < d
  · rw [decide_eq_true hj, Bool.true_and]
    have hmod (s : ℕ) : s % d = (j + d - r) % d ↔ (r + s) % d = j := by
      rw [← Nat.mod_eq_of_lt hj, ← ZMod.natCast_eq_natCast_iff',
        ← ZMod.natCast_eq_natCast_iff']
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
        eq_sub_iff_add_eq, add_comm (s : ZMod d), Nat.mod_eq_of_lt hj]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, testBit_reach hd hR, testBit_reach hd hE, hj, true_and,
      Nat.mod_lt _ hd]
    constructor
    · rintro ⟨w, hw, hwR, hsum⟩
      by_cases hrw : r ∈ w
      · right
        have hp := List.perm_cons_erase hrw
        have hl := hp.length_eq
        have hs := hp.sum_eq
        refine ⟨w.erase r, by simp at hl; omega, fun a ha => hwR a (List.mem_of_mem_erase ha),
          (hmod _).mpr ?_⟩
        rw [List.sum_cons] at hs
        rwa [← hs]
      · exact Or.inl ⟨w, hw, fun a ha => (List.mem_cons.mp (hwR a ha)).resolve_left
          (fun h => hrw (h ▸ ha)), hsum⟩
    · rintro (⟨w, hw, hwE, hsum⟩ | ⟨w, hw, hwR, hsum⟩)
      · exact ⟨w, hw, fun a ha => List.mem_cons_of_mem _ (hwE a ha), hsum⟩
      · exact ⟨r :: w, by simp; omega, fun a ha => (List.mem_cons.mp ha).elim
          (fun h => h.symm ▸ List.mem_cons_self) (hwR a), by simpa using (hmod _).mp hsum⟩
  · have hzero (k' : ℕ) (L : List ℕ) : (reach d L k').testBit j = false :=
      Bool.eq_false_iff.mpr (fun h => hj (low_reach hd L k' j h))
    rw [hzero, hzero, decide_eq_false hj, Bool.false_and, Bool.false_or]

/-- The masks obtained by the shared sumset computation. -/
private def reachSums (d : ℕ) (E : List ℕ) : Sums :=
  ⟨reach d E 1, reach d E 2, reach d E 3, reach d E 4, reach d E 5⟩

private theorem adjoin_reachSums {r : ℕ} {E : List ℕ} (hr : r < d) (hE : ∀ a ∈ E, a < d) :
    adjoin d r (reachSums d E) = reachSums d (r :: E) := by
  unfold reachSums adjoin
  rw [reach_cons hr hE 4, reach_cons hr hE 3, reach_cons hr hE 2, reach_cons hr hE 1,
    reach_cons hr hE 0]
  rfl

/-- A passing subtree checks the support of each increasing extension within its fuel. -/
private theorem supportOK_of_visit {E Q : List ℕ} {next fuel : ℕ}
    (hE : ∀ a ∈ E, a < d) (hQ : ∀ a ∈ Q, next ≤ a ∧ a < d)
    (hsort : Q.Pairwise (· < ·)) (hfuel : Q.length ≤ fuel)
    (hmiss : (reach d (Q.reverse ++ E) 5).testBit b = false)
    (h : visit d b next E (reachSums d E) fuel = true) :
    supportOK d b (Q.reverse ++ E) (reach d (Q.reverse ++ E) 5) = true := by
  induction Q generalizing E next fuel with
  | nil =>
    simp only [List.reverse_nil, List.nil_append] at hmiss ⊢
    cases fuel with
    | zero => simpa only [visit, reachSums, hmiss, Bool.cond_false] using h
    | succ fuel =>
      rw [visit, show (reachSums d E).five = reach d E 5 from rfl, hmiss, Bool.cond_false,
        Bool.and_eq_true] at h
      exact h.1
  | cons r Q ih =>
    have hr := hQ r List.mem_cons_self
    have hsub (a : ℕ) (ha : a ∈ E) : a ∈ (r :: Q).reverse ++ E := List.mem_append_right _ ha
    have hEhit : (reach d E 5).testBit b = false := Bool.eq_false_iff.mpr fun hh => by
      have := testBit_reach_mono hsub 5 b hh
      rw [hmiss] at this
      contradiction
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      rw [visit, show (reachSums d E).five = reach d E 5 from rfl, hEhit, Bool.cond_false,
        Bool.and_eq_true, List.all_eq_true] at h
      have hmem : r ∈ List.range' next (d - next) := List.mem_range'_1.mpr ⟨hr.1, by omega⟩
      have hnext := h.2 r hmem
      rw [adjoin_reachSums hr.2 hE] at hnext
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hmiss ⊢
      exact ih (by simpa using And.intro hr.2 hE)
        (fun a ha => ⟨by have := (List.pairwise_cons.mp hsort).1 a ha; omega,
          (hQ a (List.mem_cons_of_mem _ ha)).2⟩) (List.pairwise_cons.mp hsort).2
        (by simpa using hfuel) hmiss hnext

/-- Reversal preserves the reached residues. -/
private theorem reach_reverse (E : List ℕ) (hE : ∀ r ∈ E, r < d) (k : ℕ) :
    reach d E.reverse k = reach d E k := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_reach hd hE, testBit_reach hd (by simpa using hE)]
  simp

/-- A passing check covers the reversed label list of a support whose sums miss the target. -/
theorem supportOK_of_check {A : Finset (ZMod d)} (hd : 8 ≤ d) (hA : Support d 5 A)
    (hmiss : ¬ WordSum A 5 (b : ZMod d)) (h : check d b (List.range' 1 (d - 1)) = true) :
    supportOK d b (labelList A).reverse (reach d (labelList A) 5) = true := by
  have hrange (r : ℕ) (hr : r ∈ labelList A) := labelList_range hr
  have htarget : (reach d (labelList A).reverse 5).testBit b = false :=
    Bool.eq_false_iff.mpr fun hh => hmiss (wordSum_of_hit hA.zero_mem (by simp) hh)
  have hsort := labelList_pairwise A
  have hsize := hA.card
  have hlen := labelList_length hA.zero_mem
  have hrev : reach d (labelList A).reverse 5 = reach d (labelList A) 5 :=
    reach_reverse _ (fun r hr => (hrange r hr).2) _
  rw [← hrev]
  cases hE : labelList A with
  | nil =>
    have hd' : Nat.ble (8 * (([].reverse : List ℕ).length + 1)) d = true :=
      Nat.ble_eq.mpr (by simp; omega)
    simp only [supportOK, hd', Bool.true_or]
  | cons r Q =>
    have hr := hrange r (by simp [hE])
    have hmem : r ∈ List.range' 1 (d - 1) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hroot := List.all_eq_true.mp h r hmem
    have hempty : emptySums = reachSums d [] := rfl
    rw [hempty, adjoin_reachSums hr.2 (by simp)] at hroot
    rw [hE, List.reverse_cons] at htarget
    rw [List.reverse_cons]
    rw [hE, List.length_cons] at hlen
    rw [hE, List.pairwise_cons] at hsort
    exact supportOK_of_visit (by simpa using hr.2)
      (fun a ha => ⟨by have := hsort.1 a ha; omega, (hrange a (by simp [hE, ha])).2⟩) hsort.2
      (by omega) htarget hroot

variable {A : Finset (ZMod d)} {μ : ZMod d → ℝ}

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

private theorem card_projection_le {A : Finset (ZMod 33)} (h0 : 0 ∈ A) :
    (A.image (ZMod.cast : ZMod 33 → ZMod 11)).card ≤
      (((0 :: (labelList A).reverse).map fun r => r % 11).eraseDups.length) := by
  classical
  let L := 0 :: (labelList A).reverse
  have hA : A = L.toFinset.image (Nat.cast : ℕ → ZMod 33) := by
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
  let D := L.map fun r => r % 11
  have hD : A.image (ZMod.cast : ZMod 33 → ZMod 11) =
      D.toFinset.image (Nat.cast : ℕ → ZMod 11) := by
    have hlabels : D.toFinset = L.toFinset.image (fun r => r % 11) := by
      ext r
      simp [D, Finset.mem_image, List.mem_map]
    rw [hA, hlabels, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun r _ => by
      change ZMod.cast (r : ZMod 33) = ((r % 11 : ℕ) : ZMod 11)
      rw [ZMod.cast_natCast (by decide : 11 ∣ 33), ZMod.natCast_mod]
  rw [hD]
  refine Finset.card_image_le.trans ?_
  change D.toFinset.card ≤ D.eraseDups.length
  have hdup : D.eraseDups.toFinset = D.toFinset := by
    ext r
    simp
  exact hdup ▸ List.toFinset_card_le D.eraseDups

/-- A passing order and target gives the mass cap or the projected support bound. -/
private theorem topCap_of_check (hd : 8 ≤ d) (h : check d b (List.range' 1 (d - 1)) = true)
    (hA : Support d 5 A) (hmiss : ¬ WordSum A 5 (b : ZMod d))
    (hrows : PackingRows d A b (4 / 21) μ) :
    (∑ r, μ r ≤ d * (1 / 42)) ∨ (d = 33 ∧ b = 3 ∧ (A.image (ZMod.cast : ZMod d → ZMod 11)).card ≤ 3) := by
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
    · simp only [projectionOK, Bool.and_eq_true] at he
      have hd33 : d = 33 := Nat.eq_of_beq_eq_true he.1.1
      refine Or.inr ⟨hd33, Nat.eq_of_beq_eq_true he.1.2, ?_⟩
      subst d
      exact (card_projection_le hA.zero_mem).trans (Nat.ble_eq.mp he.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check33_first : check 33 3 (List.range' 1 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check33_second : check 33 3 (List.range' 5 3) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check33_third : check 33 3 (List.range' 8 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option Elab.async false in
private theorem check33_fourth : check 33 3 (List.range' 12 21) = true := by
  decide +kernel

attribute [local irreducible] check in
private theorem check33_3 : check 33 3 (List.range' 1 (33 - 1)) = true := by
  exact check_range_append (check_range_append check33_first check33_second)
    (check_range_append check33_third check33_fourth)

attribute [local irreducible] check in
/-- At order 33, a top support either meets the existing cap or projects to three labels. -/
theorem cap_or_projection {A : Finset (ZMod 33)} {μ : ZMod 33 → ℝ}
    (hA : Support 33 5 A) (hmiss : ¬ WordSum A 5 (3 : ZMod 33))
    (hrows : PackingRows 33 A 3 (4 / 21) μ) :
    (∑ r, μ r ≤ 33 * (1 / 42)) ∨
      (A.image (ZMod.cast : ZMod 33 → ZMod 11)).card ≤ 3 := by
  rcases topCap_of_check (by decide) check33_3 hA hmiss hrows with h | ⟨_, _, h⟩
  · exact Or.inl h
  · exact Or.inr h

end Erdos361.Certificates.LowBandsDense.Band5Top33
