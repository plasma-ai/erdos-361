module

public import Erdos361.Certificates.Residues.Checker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
import Erdos361.Certificates.Dense.Sound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Soundness of the short-prefix residue certificate -/

@[expose] public section

namespace Erdos361.Certificates.Residues

/-- Site bounds and the two word bounds for the widths of the residue classes. -/
structure WidthsHold (d b strip : ℕ) (E : Finset ℕ) (c : ℝ) (w : ℕ → ℝ) : Prop where
  /-- The width of each represented residue is nonnegative. -/
  nonneg : ∀ r ∈ insert 0 E, 0 ≤ w r
  /-- Each such width is at most the cutoff. -/
  site : ∀ r ∈ insert 0 E, w r ≤ c
  /-- A target word bounds its total width, including the two zero widths for a hole word. -/
  word : ∀ t : Term, (∀ r ∈ t.word, r ∈ E) → t.word.sum % d = b → 2 ≤ t.word.length →
    (t.labels.map w).sum ≤ (slope d strip t : ℝ) * c - (constant d strip t).val

/-- The ramp of row 10. -/
noncomputable def ramp (c : ℝ) : ℝ := (2 * c - 1 / 4) / 5

private theorem endpoint_val {strip : ℕ} (hs : strip ≤ 2) :
    (endpoints strip).1.2.val = ramp (endpoints strip).1.1.val ∧
      (endpoints strip).2.2.val = ramp (endpoints strip).2.1.val := by
  interval_cases strip <;> norm_num [endpoints, ramp, NQ.val_ofFrac]

private theorem totalConstant_val (d strip : ℕ) (terms : List Term) :
    ((totalConstant d strip terms).val : ℝ) =
      (terms.map fun t => (t.weight : ℝ) * (constant d strip t).val).sum := by
  induction terms with
  | nil => simp [totalConstant, NQ.val_ofNat]
  | cons t ts ih => simp [totalConstant, NQ.val_add, NQ.val_nsmul, ih]

private theorem cast_sum_nat (l : List ℕ) : ((l.sum : ℕ) : ℝ) = (l.map Nat.cast).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem sum_affine (d strip : ℕ) (terms : List Term) (c : ℝ) :
    (terms.map fun t => (t.weight : ℝ) *
        ((slope d strip t : ℝ) * c - (constant d strip t).val)).sum =
      (terms.map fun t => (↑(Nat.mul t.weight (slope d strip t)) : ℝ)).sum * c -
        (terms.map fun t => (t.weight : ℝ) * (constant d strip t).val).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_eq, Nat.cast_mul]; ring

private theorem dualCost_le {d b strip : ℕ} {cert : Cert} {c : ℝ} {E : Finset ℕ} {w : ℕ → ℝ}
    (h : certOK d b strip cert = true) (hE : E.sort (· ≤ ·) = cert.support)
    (h0 : 0 ∉ E) (hw : WidthsHold d b strip E c w) :
    (cert.scale : ℝ) * (∑ r ∈ insert 0 E, w r) ≤
      (totalSlope d strip cert : ℝ) * c - (totalConstant d strip cert.terms).val := by
  simp only [certOK, Bool.and_eq_true_iff, Nat.blt_eq, Nat.ble_eq, List.all_eq_true,
    Dense.Kernel.mem_iff, Dense.Kernel.sum_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨_, hwords⟩, _⟩, _⟩ := h
  let L := insert 0 E
  have hLS : (0 :: cert.support).toFinset = L := by simp [← hE, L]
  have hnodup : (0 :: cert.support).Nodup := by simp [← hE, h0]
  have hsupport (t : Term) (ht : t ∈ cert.terms) (r : ℕ) (hr : r ∈ t.word) : r ∈ E := by
    have hm := ((hwords t ht).1.2 r hr).2
    rwa [← hE, Finset.mem_sort] at hm
  have hmem (t : Term) (ht : t ∈ cert.terms) (r : ℕ) (hr : r ∈ t.labels) : r ∈ L := by
    cases hh : t.holes <;> simp [Term.labels, hh] at hr
    · exact Finset.mem_insert_of_mem (hsupport t ht r hr)
    · rcases hr with rfl | hr
      · simp [L]
      · exact Finset.mem_insert_of_mem (hsupport t ht r hr)
  have hterm (t : Term) (ht : t ∈ cert.terms) :
      (t.labels.map w).sum ≤ (slope d strip t : ℝ) * c - (constant d strip t).val := by
    exact hw.word t (hsupport t ht) (hwords t ht).2 (hwords t ht).1.1
  have hweighted : (∑ r ∈ L, (Dense.Kernel.load r cert.words : ℝ) * w r) ≤
      (cert.terms.map fun t => (t.weight : ℝ) *
        ((slope d strip t : ℝ) * c - (constant d strip t).val)).sum := by
    rw [← Dense.sum_words_eq_sum_load w cert.words, Cert.words, List.map_map]
    refine List.sum_le_sum fun t ht => ?_
    change (t.weight : ℝ) * (∑ r ∈ L, (t.labels.count r : ℝ) * w r) ≤ _
    rw [← Dense.sum_map_eq_sum_count (hmem t ht)]
    exact mul_le_mul_of_nonneg_left (hterm t ht) (Nat.cast_nonneg _)
  have hfill : (∑ r ∈ L, (cert.filler r : ℝ) * w r) ≤
      (Dense.Kernel.sum ((0 :: cert.support).map cert.filler) : ℝ) * c := by
    calc ∑ r ∈ L, (cert.filler r : ℝ) * w r
        ≤ ∑ r ∈ L, (cert.filler r : ℝ) * c :=
          Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hw.site r hr) (Nat.cast_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul, Dense.Kernel.sum_eq, cast_sum_nat, List.map_map,
          ← List.sum_toFinset _ hnodup, hLS]
        rfl
  calc (cert.scale : ℝ) * (∑ r ∈ L, w r)
      = ∑ r ∈ L, (cert.scale : ℝ) * w r := Finset.mul_sum _ _ _
    _ ≤ ∑ r ∈ L, ((Dense.Kernel.load r cert.words : ℝ) + (cert.filler r : ℝ)) * w r := by
      refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (hw.nonneg r hr)
      exact_mod_cast (show cert.scale ≤ Dense.Kernel.load r cert.words + cert.filler r by
        simp only [Cert.filler, Nat.sub_eq]; omega)
    _ ≤ _ := by
      simp only [add_mul, Finset.sum_add_distrib]
      have h := add_le_add hweighted hfill
      rw [totalSlope, Dense.Kernel.sum_eq, Nat.add_eq, Nat.cast_add, cast_sum_nat,
        List.map_map, totalConstant_val]
      rw [sum_affine] at h
      simp only [Function.comp_def]
      nlinarith only [h]

private theorem endpoint_sound {d strip : ℕ} {cert : Cert} {p : NQ × NQ}
    (h : endpointOK d strip cert p = true) :
    (totalSlope d strip cert : ℝ) * p.1.val ≤
      (cert.scale : ℝ) * d * p.2.val + (totalConstant d strip cert.terms).val := by
  have h' := (NQ.le_iff _ _).mp h
  rw [NQ.val_nsmul, NQ.val_add, NQ.val_nsmul, Nat.mul_eq, Nat.cast_mul] at h'
  exact_mod_cast h'

/-- A valid certificate bounds the sum of represented widths by the scaled ramp across the strip. -/
theorem certOK_sound {d b strip : ℕ} {cert : Cert} {c : ℝ} {E : Finset ℕ} {w : ℕ → ℝ}
    (h : certOK d b strip cert = true) (hstrip : strip ≤ 2)
    (hlo : (endpoints strip).1.1.val ≤ c) (hhi : c ≤ (endpoints strip).2.1.val)
    (hE : E.sort (· ≤ ·) = cert.support) (h0 : 0 ∉ E) (hw : WidthsHold d b strip E c w) :
    (∑ r ∈ insert 0 E, w r) ≤ d * ramp c := by
  have hdual := dualCost_le h hE h0 hw
  simp only [certOK, Bool.and_eq_true_iff, Nat.blt_eq] at h
  obtain ⟨⟨⟨hscale, _⟩, hleft⟩, hright⟩ := h
  have hscale' : (0 : ℝ) < cert.scale := by exact_mod_cast hscale
  apply le_of_mul_le_mul_left _ hscale'
  have hleft := endpoint_sound hleft
  have hright := endpoint_sound hright
  obtain ⟨h1, h2⟩ := endpoint_val hstrip
  rw [h1] at hleft
  rw [h2] at hright
  unfold ramp at hleft hright ⊢
  rcases le_total 0 ((totalSlope d strip cert : ℝ) - 2 * cert.scale * d / 5) with hs | hs
  · have hstep := mul_le_mul_of_nonneg_left hhi hs
    nlinarith only [hright, hstep, hdual]
  · have hstep := mul_le_mul_of_nonpos_left hlo hs
    nlinarith only [hleft, hstep, hdual]

private theorem support_mem {d b : ℕ} {E : Finset ℕ} (hd : 0 < d)
    (hE : ∀ r ∈ E, 0 < r ∧ r < d ∧ r ≠ b)
    (hp : ∀ r ∈ E, ∀ s ∈ E, (r + s) % d ≠ b) : E.sort (· ≤ ·) ∈ supports d b := by
  have hsub : List.Sublist (E.sort (· ≤ ·)) (labels d b) := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (Finset.sort_nodup _ _)
      intro r hr
      have hr' : r ∈ E := by simpa using hr
      obtain ⟨hr₁, hr₂, hr₃⟩ := hE r hr'
      rw [labels, List.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [List.mem_range'_1, Nat.sub_eq]
        omega
      · rw [Bool.not_eq_true', ← Bool.not_eq_true]
        exact fun h => hr₃ (Nat.beq_eq.mp h)
    · exact Finset.pairwise_sort _ _
    · exact List.pairwise_le_range'.filter _
  have hlen : (E.sort (· ≤ ·)).length < d :=
    hsub.length_le.trans_lt ((List.length_filter_le _ _).trans_lt (by
      simp only [List.length_range', Nat.sub_eq]
      omega))
  have hpair : pairsMiss d b (E.sort (· ≤ ·)) = true := by
    simp only [pairsMiss, List.all_eq_true, Finset.mem_sort, Bool.not_eq_true',
      ← Bool.not_eq_true, Nat.beq_eq, Nat.add_eq]
    exact hp
  rw [supports, List.mem_flatMap]
  refine ⟨(E.sort (· ≤ ·)).length, List.mem_range.mpr hlen, ?_⟩
  exact List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_sublistsLen.mpr ⟨hsub, rfl⟩), hpair⟩

/-- A checked strip covers every admissible support with labels in `(0, d)` missing `b`. -/
theorem stripOK_sound {d b strip : ℕ} {cs : List Cert} {c : ℝ} {E : Finset ℕ} {w : ℕ → ℝ}
    (h : stripOK d b strip cs = true) (hd : 0 < d) (hstrip : strip ≤ 2)
    (hlo : (endpoints strip).1.1.val ≤ c) (hhi : c ≤ (endpoints strip).2.1.val)
    (hE : ∀ r ∈ E, 0 < r ∧ r < d ∧ r ≠ b)
    (hp : ∀ r ∈ E, ∀ s ∈ E, (r + s) % d ≠ b) (hw : WidthsHold d b strip E c w) :
    (∑ r ∈ insert 0 E, w r) ≤ d * ramp c := by
  have hcov := support_mem hd hE hp
  obtain ⟨hlist, hcert⟩ := Bool.and_eq_true_iff.mp h
  rw [← beq_iff_eq.mp hlist, List.mem_map] at hcov
  obtain ⟨cert, hm, hsort⟩ := hcov
  exact certOK_sound (List.all_eq_true.mp hcert cert hm) hstrip hlo hhi hsort.symm
    (fun h0 => (Nat.lt_irrefl 0 (hE 0 h0).1)) hw

/-- The conductor ceiling used by the short-prefix row. -/
noncomputable def ceiling (d strip : ℕ) (c : ℝ) : ℝ :=
  if d = 4 then if strip = 0 then 1 / 4 else 1 - 2 * c
  else if d = 5 then 3 / 22 else (12 - (d : ℝ)) / 66

/-- The word conditions on minima and zero-class loss give the two width conditions
used by the checker. -/
theorem widthsHold_of_minima {d b strip : ℕ} {E : Finset ℕ} {c w : ℝ} {z : ℕ → ℝ}
    (hw : 0 ≤ w ∧ w ≤ c) (hz : ∀ r ∈ E, 0 ≤ z r ∧ z r ≤ c) (hzero : 0 ∉ E)
    (hword : ∀ word : List ℕ, (∀ r ∈ word, r ∈ E) → word.sum % d = b → 2 ≤ word.length →
      1 - ceiling d strip c ≤ (word.map z).sum ∧ 1 ≤ (word.map z).sum + 2 * w) :
    WidthsHold d b strip E c (fun r => if r = 0 then c - w else c - z r) := by
  have hsite (r : ℕ) (hr : r ∈ insert 0 E) :
      0 ≤ (if r = 0 then w else z r) ∧ (if r = 0 then w else z r) ≤ c := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · simpa using hw
    · simpa [show r ≠ 0 from fun hr' => hzero (hr' ▸ hr)] using hz r hr
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have h := (hsite r hr).2
    split_ifs at h ⊢ <;> linarith
  · intro r hr
    have h := (hsite r hr).1
    split_ifs at h ⊢ <;> linarith
  · intro t hE hhit hlen
    have h := hword t.word hE hhit hlen
    have hsum : (t.word.map (fun r => if r = 0 then c - w else c - z r)).sum =
        (t.word.length : ℝ) * c - (t.word.map z).sum := by
      calc (t.word.map (fun r => if r = 0 then c - w else c - z r)).sum
          = (t.word.map (fun r => c - z r)).sum := by
            congr 1
            apply List.map_congr_left
            intro r hr
            exact ite_eq_right (fun hr' : r = 0 => hzero (hr' ▸ hE r hr))
        _ = _ := by
          induction t.word with
          | nil => simp
          | cons r rs ih => simp only [List.map_cons, List.length_cons, Nat.cast_succ, List.sum_cons, ih]; ring
    cases hh : t.holes with
    | true =>
      simp only [Term.labels, slope, constant, hh, Bool.cond_true, List.map_cons, List.sum_cons,
        ite_true, hsum, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat, NQ.val_ofNat,
        Nat.cast_one]
      norm_num
      nlinarith only [h.2]
    | false =>
      simp only [Term.labels, slope, constant, hh, Bool.cond_false, hsum]
      by_cases hd : d = 4
      · subst d
        by_cases hs : strip = 0
        · subst strip
          norm_num [ceiling, NQ.val_ofFrac] at h ⊢
          linarith [h.1]
        · have hs' : Nat.blt 0 strip = true := Nat.blt_eq.mpr (Nat.pos_of_ne_zero hs)
          simp only [Nat.beq_refl, hs', Bool.and_self, Bool.cond_true, cond_beq, ite_eq_right hs,
            NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero, Nat.sub_eq, Nat.cast_sub hlen, sub_zero]
          simp [ceiling, hs] at h
          norm_num
          nlinarith only [h.1]
      · by_cases hd' : d = 5
        · subst d
          norm_num [ceiling, NQ.val_ofFrac] at h ⊢
          linarith [h.1]
        · rw [cond_beq, ite_eq_right hd, cond_beq, ite_eq_right hd', NQ.val_ofFrac _ (by decide)]
          have hd'' : Nat.beq d 4 = false := beq_eq_false_iff_ne.mpr hd
          simp only [hd'', Bool.false_and, Bool.cond_false, Nat.add_eq, Nat.cast_add,
            Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat]
          simp [ceiling, hd, hd'] at h
          push_cast
          nlinarith only [h.1]

end Erdos361.Certificates.Residues
