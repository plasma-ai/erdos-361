module

public import Erdos361.Certificates.LowBandsDense.Band5Onset.Checker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the aperiodic Band 5 onset duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Onset

open Band5Transport (Column columns label Word wordOK)

/-- Interpret the columns as the scaled mass, missing span and least positive height. -/
noncomputable def value (a : ℝ) (m z : ℕ → ℝ) : Column → ℝ
  | .cutoff => 42 * a
  | .mass i => 42 * m i
  | .onset i => 8 - 42 * z i

private theorem wordOK_sound {A W : List ℕ} (h : wordOK A W = true) : Word A W := by
  simpa [wordOK, Word, List.all_eq_true] using h

private theorem completes_sound {d b i j : ℕ} {A : List ℕ}
    (h : completes d b A i j = true) : Completes d b A i j := by
  simpa [completes, Completes, List.any_eq_true] using h

private theorem coarseOK_sound {d b e : ℕ} (h : coarseOK d b e = true) :
    2 ≤ e ∧ e < d ∧ e ∣ d ∧ b % e ≠ 0 := by
  simpa [coarseOK, Bool.and_eq_true, and_assoc] using h

theorem sum_mass (a : ℝ) (m z : ℕ → ℝ) (W : List ℕ) :
    ((W.map Column.mass).map (value a m z)).sum = 42 * (W.map m).sum := by
  induction W with
  | nil => simp
  | cons i W ih => simp only [List.map_cons, List.sum_cons, value, ih, mul_add]

private theorem sum_onset (a : ℝ) (m z : ℕ → ℝ) (W : List ℕ) :
    ((W.map Column.onset).map (value a m z)).sum =
      8 * (W.length : ℝ) - 42 * (W.map z).sum := by
  induction W with
  | nil => simp
  | cons i W ih =>
    simp only [List.map_cons, List.sum_cons, value, ih, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    linarith

private theorem sum_coarse (a : ℝ) (m z : ℕ → ℝ) (W : List ℕ) :
    ((W.flatMap fun i => List.replicate 4 (Column.mass i)).map (value a m z)).sum =
      168 * (W.map m).sum := by
  induction W with
  | nil => simp
  | cons i W ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, value, ih, List.map_cons, List.sum_cons]
    norm_num
    linarith

private theorem mass_onset_sum {d b r : ℕ} {A W : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    (hp : Physical d b r A a m z) (hW : ∀ i ∈ W, i ∈ A) :
    (W.map m).sum + (W.map z).sum ≤ (W.length : ℝ) * u := by
  induction W with
  | nil => simp
  | cons i W ih =>
    have hi := hp.box i (hW i (by simp))
    have hrest := ih (fun j hj => hW j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    linarith

theorem value_nonneg {d b r : ℕ} {A : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    (hp : Physical d b r A a m z) (c : Column) (hc : c ∈ columns A) :
    0 ≤ value a m z c := by
  cases c with
  | cutoff => exact mul_nonneg (by norm_num) hp.scale_nonneg
  | mass i => exact mul_nonneg (by norm_num) (hp.mass_nonneg i (by simpa [columns] using hc))
  | onset i =>
    have hi : i ∈ A := by simpa [columns] using hc
    have hbox := hp.box i hi
    have hm := hp.mass_nonneg i hi
    dsimp [u] at hbox
    change 0 ≤ 8 - 42 * z i
    linarith

private theorem upper_sound {d b r : ℕ} {A : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    (hp : Physical d b r A a m z) (c : Column) (hc : c ∈ columns A) :
    value a m z c ≤ (upperBound c : ℝ) := by
  cases c with
  | cutoff =>
    have hx := hp.scale_le
    norm_num [upperBound, value]
    linarith
  | mass i =>
    have hi : i ∈ A := by simpa [columns] using hc
    have hz := hp.scale_nonneg.trans (hp.onset i hi)
    have hbox := hp.box i hi
    norm_num [upperBound, value]
    dsimp [u] at hbox
    linarith
  | onset i =>
    have hi : i ∈ A := by simpa [columns] using hc
    have hz := hp.scale_nonneg.trans (hp.onset i hi)
    norm_num [upperBound, value]
    linarith

private theorem pair_sound {d b r i j : ℕ} {A : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    (hp : Physical d b r A a m z) (hi : i ∈ A) (hj : j ∈ A)
    (hij : A.contains ((i + j) % d) = false ∨ completes d b A i j = true) :
    m i + m j ≤ u :=
  hp.pair i hi j hj (hij.imp (fun h hm => by rw [List.contains_iff_mem.mpr hm] at h; contradiction) completes_sound)

theorem row_sound {d b r : ℕ} {A sparse dense : List ℕ}
    {a : ℝ} {m z : ℕ → ℝ} {row : Row}
    (hp : Physical d b r A a m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ u) (hde : ∀ i ∈ dense, u < 2 * m i)
    (hr : rowOK d b r A sparse dense row = true) :
    (((row.terms d A).1.map (value a m z)).sum -
      ((row.terms d A).2.map (value a m z)).sum) ≤ (row.bound d : ℝ) := by
  cases row with
  | upper c =>
    have hc : c ∈ columns A := by simpa [rowOK] using hr
    simpa [Row.terms, Row.bound] using upper_sound hp c hc
  | box i =>
    have hi : i ∈ A := by simpa [rowOK] using hr
    have h := hp.box i hi
    norm_num [Row.terms, Row.bound, value, u] at h ⊢
    linarith
  | onset i =>
    have hi : i ∈ A := by simpa [rowOK] using hr
    have h := hp.onset i hi
    norm_num [Row.terms, Row.bound, value]
    linarith
  | zeroOnset => norm_num [Row.terms, Row.bound, value, hp.zero_onset]
  | closure W =>
    have hW := wordOK_sound (by simpa [rowOK] using hr)
    have h := hp.closure W hW
    by_cases hlabel : label d W ∈ A <;>
      norm_num [-List.map_map, Row.terms, Row.bound, sum_onset, hlabel, value, u] at h ⊢ <;> linarith
  | shifted W =>
    simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at hr
    have h := hp.shifted W (wordOK_sound hr.1) hr.2
    norm_num [-List.map_map, Row.terms, Row.bound, sum_onset, value, u] at h ⊢
    linarith
  | pair i j =>
    simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem] at hr
    have h := pair_sound hp hr.1.1 hr.1.2 hr.2
    norm_num [Row.terms, Row.bound, value, u] at h ⊢
    linarith
  | half i =>
    simp only [rowOK, Bool.and_eq_true, List.contains_iff_mem] at hr
    have h := hp.pair i hr.1 i hr.1 (Or.inr (completes_sound hr.2))
    norm_num [Row.terms, Row.bound, value, u] at h ⊢
    linarith
  | strip i =>
    simp only [rowOK, Bool.and_eq_true, List.contains_iff_mem] at hr
    have h := hp.strip i hr.1 (completes_sound hr.2)
    norm_num [Row.terms, Row.bound, value, u, nsmul_eq_mul] at h ⊢
    linarith
  | coarse e q =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨he, hed, hev, hb⟩ := coarseOK_sound hr.1
    have h := hp.coarse e q he hed hev hb hr.2
    simp only [Row.terms, Row.bound, List.map_append, List.sum_append, sum_coarse,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul, value, List.map_nil, List.sum_nil,
      sub_zero, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    norm_num [u] at h
    nlinarith only [h]
  | coarseAbsent e q =>
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hr
    obtain ⟨he, hed, hev, hb⟩ := coarseOK_sound hr.1.1
    have h := hp.coarseAbsent e q he hed hev hb hr.1.2 hr.2
    simp only [Row.terms, Row.bound, sum_coarse, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, value, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    norm_num [u] at h
    nlinarith only [h]
  | zero W =>
    simp only [rowOK, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hr
    have hW := wordOK_sound hr.1.2
    have h := hp.zero (hde 0 hr.1.1) W hW hr.2
    have hb := mass_onset_sum hp (fun i hi => (hW.2 i hi).2)
    norm_num [-List.map_map, Row.terms, Row.bound, sum_mass, value, u] at h hb ⊢
    linarith
  | dense i W =>
    simp only [rowOK, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne,
      beq_iff_eq, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨hi, hne⟩, hdi⟩, hW⟩, hj⟩, hn⟩ := hr
    have h := hp.dense i hi hne (hde i hdi) W (wordOK_sound hW) hj hn
    norm_num [-List.map_map, Row.terms, Row.bound, sum_mass, u] at h ⊢
    linarith
  | sparseHalf i =>
    have hi : i ∈ sparse := by simpa [rowOK] using hr
    have h := hsp i hi
    norm_num [Row.terms, Row.bound, value, u] at h ⊢
    linarith
  | denseHalf i =>
    have hi : i ∈ dense := by simpa [rowOK] using hr
    have h := hde i hi
    norm_num [Row.terms, Row.bound, value, u] at h ⊢
    linarith

theorem sum_count (v : Column → ℝ) (cs : List Column) (F : Finset Column)
    (hcs : ∀ c ∈ cs, c ∈ F) :
    (∑ c ∈ F, (cs.count c : ℝ) * v c) = (cs.map v).sum := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  symm
  apply Finset.sum_subset
  · intro c hc
    exact hcs c (List.mem_toFinset.mp hc)
  · intro c _ hc
    simp [List.count_eq_zero.mpr (fun h => hc (List.mem_toFinset.mpr h))]

theorem sum_coeff (v : Column → ℝ) (ts : List Column × List Column)
    (F : Finset Column) (hpos : ∀ c ∈ ts.1, c ∈ F) (hneg : ∀ c ∈ ts.2, c ∈ F) :
    (∑ c ∈ F, (coeff ts c : ℝ) * v c) = (ts.1.map v).sum - (ts.2.map v).sum := by
  simp only [coeff, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
  rw [sum_count v ts.1 F hpos, sum_count v ts.2 F hneg]

theorem cast_sum {α : Type*} (f : α → ℤ) (L : List α) :
    (((L.map f).sum : ℤ) : ℝ) = (L.map fun a => (f a : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- A checked dual proves the mass bound or rules out its entire branch. -/
theorem dualOK_sound {d b r : ℕ} {A sparse dense : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    {empty : Bool} {scale : ℕ} {dual : Dual}
    (hc : dualOK d b r A sparse dense empty scale dual = true)
    (hp : Physical d b r A a m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ u) (hde : ∀ i ∈ dense, u < 2 * m i) :
    (A.map m).sum ≤ (d : ℝ) / 42 := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hc
  let F := (columns A).toFinset
  let v := value a m z
  let w (t : Row × ℕ) : ℝ := t.2
  let c (t : Row × ℕ) (j : Column) : ℝ := coeff (t.1.terms d A) j
  let rhs (t : Row × ℕ) : ℝ := t.1.bound d
  have hpos : ∀ j ∈ A.map Column.mass, j ∈ F := by
    intro j hj
    simp only [F, List.mem_toFinset, columns, List.mem_cons, List.mem_append]
    exact Or.inl (Or.inr hj)
  have hcost : ∑ j ∈ F, (dual.map fun t => w t * c t j).sum * v j ≤
      (dual.map fun t => w t * rhs t).sum := by
    rw [sum_load_mul_finset dual F w c v]
    apply List.sum_le_sum
    intro t ht
    obtain ⟨⟨hrow, hp'⟩, hn'⟩ := hc.1.1.2 t ht
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hdot := sum_coeff v (t.1.terms d A) F
      (fun i hi => List.mem_toFinset.mpr (hp' i hi))
      (fun i hi => List.mem_toFinset.mpr (hn' i hi))
    simpa only [c, rhs, hdot] using row_sound hp hsp hde hrow
  have hload (j : Column) (hj : j ∈ F) :
      (if empty then 0 else (scale : ℝ) * ((A.map Column.mass).count j : ℝ)) ≤
        (dual.map fun t => w t * c t j).sum := by
    have hq := hc.1.2 j (List.mem_toFinset.mp hj)
    have hr := (Int.cast_le (R := ℝ)).mpr hq
    cases empty <;> simpa [cast_sum, w, c, Function.comp_def] using hr
  have h := Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (hload j hj) (value_nonneg hp j (List.mem_toFinset.mp hj))
  have ht := h.trans hcost
  have hsc := hc.1.1.1
  have hreal : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hsc
  cases empty with
  | false =>
    simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at hc ht
    simp only [mul_assoc, ← Finset.mul_sum, sum_count v (A.map Column.mass) F hpos,
      v, sum_mass] at ht
    have hq := (Int.cast_le (R := ℝ)).mpr hc.2
    have hbound : (dual.map fun t => w t * rhs t).sum ≤ (d : ℝ) * (scale : ℝ) := by
      simpa [cast_sum, w, rhs, Function.comp_def] using hq
    have hh := ht.trans hbound
    rw [mul_comm (d : ℝ), mul_le_mul_iff_right₀ hreal] at hh
    linarith
  | true =>
    simp only [ite_true, zero_mul, Finset.sum_const_zero] at ht
    simp only [ite_true, decide_eq_true_eq] at hc
    have hq := (Int.cast_lt (R := ℝ)).mpr hc.2
    have hbound : (dual.map fun t => w t * rhs t).sum < 0 := by
      simpa [cast_sum, w, rhs, Function.comp_def] using hq
    exact False.elim (not_lt_of_ge ht hbound)

/-- A checked tree proves the mass bound in both half-mass branches. -/
theorem treeOK_sound {d b r : ℕ} {A sparse dense : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    {tree : Tree} (hc : treeOK d b r A sparse dense tree = true)
    (hp : Physical d b r A a m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ u) (hde : ∀ i ∈ dense, u < 2 * m i) :
    (A.map m).sum ≤ (d : ℝ) / 42 := by
  induction tree generalizing sparse dense with
  | dual empty scale rows => exact dualOK_sound hc hp hsp hde
  | split i left right ihl ihr =>
    simp only [treeOK, Bool.and_eq_true] at hc
    by_cases hi : 2 * m i ≤ u
    · apply ihl hc.1.2 _ hde
      simpa [List.mem_cons, forall_eq_or_imp, hi] using hsp
    · apply ihr hc.2 hsp
      simpa [List.mem_cons, forall_eq_or_imp, lt_of_not_ge hi] using hde

private theorem sharpOK_sound {d b r : ℕ} {A : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    (hc : sharpOK d b A = true) (hp : Physical d b r A a m z) :
    (A.map m).sum ≤ (d : ℝ) / 42 := by
  rcases A with _ | ⟨j, A⟩
  · simp [sharpOK] at hc
  rcases A with _ | ⟨i, A⟩
  · simp [sharpOK] at hc
  rcases A with _ | ⟨k, A⟩
  swap
  · cases j <;> simp [sharpOK] at hc
  cases j
  swap
  · simp [sharpOK] at hc
  simp only [sharpOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨rfl, rfl⟩, hi⟩, hmiss⟩, hj⟩ := hc
  have hiA : i ∈ [0, i] := by simp
  have h0 : 0 ∈ [0, i] := by simp
  have hmissing : (i + i) % 9 ∉ [0, i] := by simpa using hmiss
  have hpair := hp.pair i hiA i hiA (Or.inl hmissing)
  have hbox := hp.box i hiA
  have hzero := hp.box 0 h0
  have ha := hp.scale_nonneg
  have h0onset := hp.zero_onset
  by_cases hsparse : 2 * m 0 ≤ u
  · norm_num [u] at hpair hsparse ⊢
    linarith
  · have hdense := hp.zero (lt_of_not_ge hsparse) (List.replicate 6 i)
      ⟨by simp, fun j hj => by simpa [List.eq_of_mem_replicate hj] using And.intro hi hiA⟩ hj
    norm_num [u, nsmul_eq_mul] at hzero hbox hdense ⊢
    linarith

/-- A checked survivor witness bounds its physical mass sum. -/
theorem entryOK_sound {d b r mask : ℕ} {tree : Option Tree} {a : ℝ} {m z : ℕ → ℝ}
    (hc : entryOK ((d, b, r, mask), tree) = true)
    (hp : Physical d b r (labels d mask) a m z) :
    ((labels d mask).map m).sum ≤ (d : ℝ) / 42 := by
  cases tree with
  | none => exact sharpOK_sound hc hp
  | some tree => exact treeOK_sound hc hp (by simp) (by simp)

/-- Transfer an entry check to any matching case. -/
theorem bound_of_mem {entries : List Entry} {d b r mask : ℕ} {a : ℝ} {m z : ℕ → ℝ}
    (hc : entries.all entryOK = true) (hm : (d, b, r, mask) ∈ entries.map Prod.fst)
    (hp : Physical d b r (labels d mask) a m z) :
    ((labels d mask).map m).sum ≤ (d : ℝ) / 42 := by
  obtain ⟨⟨⟨d', b', r', mask'⟩, tree⟩, he, heq⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  exact entryOK_sound (List.all_eq_true.mp hc _ he) hp

end Erdos361.Certificates.Band5Onset
