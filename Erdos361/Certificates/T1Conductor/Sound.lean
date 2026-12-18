module

public import Erdos361.Certificates.T1Conductor.Checker
public import Erdos361.Certificates.T1Conductor.Rows
public import Mathlib.Data.Finset.Sort
import Erdos361.Certificates.Dense.Sound
import Erdos361.Certificates.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of the upper-cutoff conductor checks -/

@[expose] public section

namespace Erdos361.Certificates.T1Conductor

/-- The real bound represented by a weighted word before applying its weight. -/
private noncomputable def termBound (s C : ℝ) (t : Term) : ℝ :=
  (t.slope : ℝ) * s + (t.ceilingCoeff : ℝ) * C - t.charge

/-- A valid target word gives its encoded affine bound. -/
private theorem termBound_sound {e b : ℕ} {s C : ℝ} {u : ℕ → ℝ} (hw : WordRows e b s C u)
    (hlo : 1 / 3 ≤ s) (hhi : s ≤ 1 / 2) (t : Term) (hlen : 2 ≤ t.word.length)
    (hpos : ∀ r ∈ t.word, 0 < u r) (hhit : t.word.sum % e = b) :
    (t.labels.map u).sum ≤ termBound s C t := by
  have hr := hw.word t.word hpos hhit
  rcases t with ⟨holes, word, weight⟩
  cases holes
  · simp [Term.labels, termBound, Term.slope, Term.ceilingCoeff, Term.charge]
    exact (hr.1).trans_eq (by ring)
  · change 2 ≤ word.length at hlen
    by_cases hk : 3 ≤ word.length
    · have hk' : (3 : ℝ) ≤ word.length := by exact_mod_cast hk
      have hg : 0 ≤ (word.length : ℝ) * s - 1 := by
        linarith [mul_le_mul_of_nonneg_right hk' (show 0 ≤ s by linarith)]
      have hn : Nat.blt word.length 3 = false :=
        Bool.eq_false_iff.mpr fun hh => (not_lt.mpr hk) (Nat.blt_eq.mp hh)
      rw [max_eq_right hg] at hr
      simp [Term.labels, termBound, Term.slope, Term.ceilingCoeff, Term.charge, hk, hn]
      exact (hr.2).trans_eq (by ring)
    · have heq : word.length = 2 := by omega
      have hg : (2 : ℝ) * s - 1 ≤ 0 := by linarith
      simp only [heq, Nat.cast_ofNat, max_eq_left hg, add_zero] at hr
      simpa [Term.labels, termBound, Term.slope, Term.ceilingCoeff, Term.charge, heq] using hr.2

private theorem cast_weighted_sum (ts : List Term) (k : Term → ℕ) :
    (Dense.Kernel.sum (ts.map fun t => Nat.mul t.weight (k t)) : ℝ) =
      (ts.map fun t => (t.weight : ℝ) * (k t : ℝ)).sum := by
  induction ts with
  | nil => simp [Dense.Kernel.sum]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Dense.Kernel.sum, Nat.add_eq, Nat.cast_add, ih]
    rw [Nat.mul_eq, Nat.cast_mul]

private theorem sum_scaled (xs : List ℕ) (f : ℕ → ℕ) (s : ℝ) :
    (xs.map fun r => (f r : ℝ) * s).sum = (Dense.Kernel.sum (xs.map f) : ℝ) * s := by
  induction xs with
  | nil => simp [Dense.Kernel.sum]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Dense.Kernel.sum, Nat.add_eq, Nat.cast_add, ih, add_mul]

private theorem sum_termBounds (ts : List Term) (s C : ℝ) :
    (ts.map fun t => (t.weight : ℝ) * termBound s C t).sum =
      (ts.map fun t => (t.weight : ℝ) * t.slope).sum * s +
        (ts.map fun t => (t.weight : ℝ) * t.ceilingCoeff).sum * C -
        (ts.map fun t => (t.weight : ℝ) * t.charge).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold termBound
    ring

/-- A valid dual bounds a scaled total using its weighted word and individual site rows. -/
theorem dualOK_sound {e b : ℕ} {E : Finset ℕ} {d : Dual} {s C : ℝ} {u : ℕ → ℝ}
    (hd : dualOK e b (E.sort (· ≤ ·)) d = true) (hzero : 0 ∉ E)
    (hlo : 1 / 3 ≤ s) (hhi : s ≤ 1 / 2) (hpos : ∀ r ∈ E, 0 < u r)
    (hw : WordRows e b s C u) :
    (d.scale : ℝ) * (∑ r ∈ insert 0 E, u r) ≤
      (d.slope (E.sort (· ≤ ·)) : ℝ) * s + (d.ceilingCoeff : ℝ) * C - d.charge := by
  let bins := insert 0 E
  let ts := d.terms.map (Sum.inl : Term → Term ⊕ ℕ)
  let fs := (0 :: E.sort (· ≤ ·)).map (Sum.inr : ℕ → Term ⊕ ℕ)
  let weight : Term ⊕ ℕ → ℝ := Sum.elim (fun t => t.weight) (fun r => d.filler r)
  let coeff : Term ⊕ ℕ → ℕ → ℝ :=
    Sum.elim (fun t r => t.labels.count r) (fun r i => if i = r then 1 else 0)
  let bound : Term ⊕ ℕ → ℝ := Sum.elim (termBound s C) (fun _ => s)
  have hrows := (Bool.and_eq_true_iff.mp hd).2
  have hp (t : Term) (ht : t ∈ d.terms) :
      2 ≤ t.word.length ∧ (∀ r ∈ t.word, r ∈ E) ∧ t.word.sum % e = b := by
    have hr := List.all_eq_true.mp hrows t ht
    simp only [Bool.and_eq_true_iff, Nat.ble_eq, List.all_eq_true, Dense.Kernel.mem_iff,
      Finset.mem_sort, Dense.Kernel.sum_eq, Nat.beq_eq] at hr
    exact ⟨hr.1.1.1, hr.1.2, hr.2⟩
  have hsites : (0 :: E.sort (· ≤ ·)).toFinset = bins := by simp [bins]
  have hnodup : (0 :: E.sort (· ≤ ·)).Nodup := by simp [hzero]
  have hdual := mul_sum_le_of_dual_finset (ts ++ fs) bins weight coeff bound u (d.scale : ℝ)
    (fun r _ => hw.nonneg r)
    (fun p _ => by cases p <;> exact Nat.cast_nonneg _)
    (fun p hpr => by
      rcases List.mem_append.mp hpr with hpr | hpr
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpr
        obtain ⟨hlen, hmem, hhit⟩ := hp t ht
        have hsub (r : ℕ) (hr : r ∈ t.labels) : r ∈ bins := by
          cases hh : t.holes
          · exact Finset.mem_insert_of_mem (hmem r (by simpa [Term.labels, hh] using hr))
          · simp only [Term.labels, hh, Bool.cond_true, List.mem_cons] at hr
            rcases hr with rfl | hr
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hmem r hr)
        change (∑ r ∈ bins, (t.labels.count r : ℝ) * u r) ≤ termBound s C t
        rw [← Dense.sum_map_eq_sum_count hsub]
        exact termBound_sound hw hlo hhi t hlen (fun r hr => hpos r (hmem r hr)) hhit
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hpr
        have hr' : r ∈ bins := by rw [← hsites]; exact List.mem_toFinset.mpr hr
        rw [Finset.sum_eq_single r (fun i _ hi => by simp [coeff, hi]) (fun h => (h hr').elim)]
        simpa [coeff, bound] using hw.site r)
    (fun r hr => by
      have hfill : ((fs.map fun p => weight p * coeff p r).sum : ℝ) = d.filler r := by
        simp only [fs, List.map_map, Function.comp_def, weight, coeff, Sum.elim_inr, mul_ite,
          mul_one, mul_zero, ← List.sum_toFinset _ hnodup, hsites]
        rw [Finset.sum_eq_single r (fun i _ hi => by simp [Ne.symm hi]) (fun h => (h hr).elim)]
        simp
      have hload : (ts.map fun p => weight p * coeff p r).sum = (d.load r : ℝ) := by
        simp only [ts, List.map_map, Function.comp_def, weight, coeff, Sum.elim_inl, Dual.load,
          cast_weighted_sum, Dense.Kernel.count_eq]
      rw [List.map_append, List.sum_append, hfill, hload]
      exact_mod_cast (show d.scale ≤ d.load r + d.filler r by simp only [Dual.filler, Nat.sub_eq]; omega))
  convert hdual using 1
  rw [List.map_append, List.sum_append]
  simp only [ts, fs, weight, bound, List.map_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    sum_termBounds, sum_scaled, Dual.slope, Dual.ceilingCoeff, Dual.charge,
    cast_weighted_sum, Nat.add_eq, Nat.cast_add]
  ring

/-- Sorting any admissible support gives an increasing sublist of the allowed labels. -/
theorem support_sublist {e b : ℕ} {E : Finset ℕ} (hE : ∀ r ∈ E, 0 < r ∧ r < e ∧ r ≠ b) :
    List.Sublist (E.sort (· ≤ ·)) (labels e b) := by
  apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
  · apply List.subperm_of_subset (Finset.sort_nodup _ _)
    intro r hr
    obtain ⟨hr0, hre, hrb⟩ := hE r (by simpa using hr)
    simp only [labels, List.mem_filter, List.mem_range'_1, Nat.sub_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, Nat.beq_eq]
    exact ⟨⟨hr0, by omega⟩, hrb⟩
  · exact Finset.pairwise_sort _ _
  · exact List.pairwise_le_range'.filter _

/-- A checked level supplies the claimed upper bound for all its supports. -/
theorem levelOK_sound {e b : ℕ} {E : Finset ℕ} {gates : List Gate} {g : Gate} {entries : List Entry}
    {u : ℕ → ℝ} (h : levelOK e b E.card gates entries = true) (hg : g ∈ gates)
    (hE : ∀ r ∈ E, 0 < r ∧ r < e ∧ r ≠ b)
    (hlo : (1 : ℝ) / 3 ≤ g.cutoff.val) (hhi : (g.cutoff.val : ℝ) ≤ 1 / 2)
    (hpos : ∀ r ∈ E, 0 < u r) (hw : WordRows e b g.cutoff.val g.ceiling.val u) :
    (∑ r ∈ insert 0 E, u r) ≤ (e : ℝ) * g.bound.val := by
  have hmem : E.sort (· ≤ ·) ∈ level e b E.card := by
    apply List.mem_reverse.mpr (List.mem_sublistsLen.mpr ⟨support_sublist hE, ?_⟩)
    simp
  obtain ⟨hcoverage, hentries⟩ := Bool.and_eq_true_iff.mp h
  rw [← beq_iff_eq.mp hcoverage] at hmem
  obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp hmem
  obtain ⟨hduals, hbounds⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hentries entry hentry)
  obtain ⟨d, hd, hbound⟩ := List.any_eq_true.mp (List.all_eq_true.mp hbounds g hg)
  have hvalid := List.all_eq_true.mp hduals d hd
  rw [heq] at hvalid hbound
  have hcalc := dualOK_sound hvalid (fun hz => Nat.lt_irrefl _ (hE 0 hz).1) hlo hhi hpos hw
  have hscale : 0 < (d.scale : ℝ) := by exact_mod_cast (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hvalid).1)
  have hbound' := (NQ.le_iff _ _).mp hbound
  rw [NQ.val_add, NQ.val_add, NQ.val_nsmul, NQ.val_nsmul, NQ.val_nsmul, NQ.val_ofNat,
    Nat.mul_eq, Nat.cast_mul] at hbound'
  apply le_of_mul_le_mul_left _ hscale
  have hreal : (d.slope (E.sort (· ≤ ·)) : ℝ) * g.cutoff.val +
      (d.ceilingCoeff : ℝ) * g.ceiling.val ≤ (d.scale : ℝ) * e * g.bound.val + d.charge := by
    exact_mod_cast hbound'
  linarith only [hcalc, hreal]

end Erdos361.Certificates.T1Conductor
