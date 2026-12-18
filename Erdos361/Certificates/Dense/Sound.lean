module

public import Erdos361.Certificates.Dense.Checker
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Soundness of the dense-prefix checker

`denseCap_of_levels`: if levels of certificates start at the empty support, each level
grows to the next, and every certificate passes `certOK`, then every admissible support
that is not exceptional satisfies `DenseCap`.

The proof has two parts. `mem_levels` shows that the levels contain every admissible
support, as an increasing list, by adding its labels in increasing order. `certOK_sound`
applies the dual certificate: with `x_r = w_r - floor_r ≥ 0`, the word inequalities give
`∑_c v_c (1 - δ - ∑_{r ∈ c} floor_r) ≤ ∑_c v_c ∑_{r ∈ c} x_r ≤ ∑_r x_r`, since the
multipliers load each label at most once.
-/

@[expose] public section

namespace Erdos361.Certificates.Dense

namespace Kernel

/-- `mem` decides membership. -/
theorem mem_iff (x : ℕ) (l : List ℕ) : mem x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [mem]
  | cons y l ih =>
    rw [mem, Bool.or_eq_true, ih, List.mem_cons]
    cases h : Nat.beq x y
    · simp [Nat.ne_of_beq_eq_false h]
    · simp [Nat.eq_of_beq_eq_true h]

/-- `count` counts copies. -/
theorem count_eq (x : ℕ) (l : List ℕ) : count x l = l.count x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [count, cond_beq, List.count_cons, ih]
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]

/-- `sum` is `List.sum`. -/
theorem sum_eq (l : List ℕ) : sum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [sum, List.sum_cons, ih, Nat.add_eq]

/-- The least label that may extend an increasing list is at most every label above it. -/
theorem next_le {r : ℕ} (hr : 0 < r) : ∀ {l : List ℕ}, (∀ x ∈ l, x < r) → next l ≤ r
  | [], _ => hr
  | [x], h => h x (by simp)
  | _ :: y :: l, h => next_le hr (l := y :: l) fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- `firstHit` is the `find?` of `floorWidth`. -/
theorem firstHit_eq (d b r : ℕ) :
    firstHit d b r = (List.range' 1 (d - 1)).find? (fun h => h * r % d == b) := rfl

/-- `floorWidth` computes `Dense.floorWidth`. -/
theorem val_floorWidth (d b r : ℕ) : (floorWidth d b r).val = Dense.floorWidth d b r := by
  rw [floorWidth, Dense.floorWidth, firstHit_eq]
  cases hf : (List.range' 1 (d - 1)).find? (fun h => h * r % d == b) with
  | none => simp [NQ.val, NQ.den]
  | some h =>
    have hh : 0 < h := by
      have := List.mem_range'_1.mp (List.mem_of_find?_eq_some hf)
      omega
    simp only
    rw [NQ.val_ofFrac _ hh, Nat.cast_one]

/-- `floorSum` adds the floor widths of a list. -/
theorem val_floorSum (d b : ℕ) (l : List ℕ) :
    (floorSum d b l).val = (l.map (Dense.floorWidth d b)).sum := by
  induction l with
  | nil => simp [floorSum, NQ.val, NQ.den]
  | cons r l ih => rw [floorSum, NQ.val_add, ih, val_floorWidth, List.map_cons, List.sum_cons]

/-- `weight` adds the multiplier numerators. -/
theorem weight_eq (words : List (List ℕ × ℕ)) : weight words = (words.map Prod.snd).sum := by
  induction words with
  | nil => rfl
  | cons p ps ih => rw [weight, ih, Nat.add_eq, List.map_cons, List.sum_cons]

/-- `floorSum` adds the floor widths of a list, as a real number. -/
theorem cast_floorSum (d b : ℕ) (l : List ℕ) :
    ((floorSum d b l).val : ℝ) = (l.map fun r => (Dense.floorWidth d b r : ℝ)).sum := by
  rw [val_floorSum]
  induction l with
  | nil => simp
  | cons r l ih => simp [ih]

/-- `wordFloors` adds the weighted floor widths of the words, as a real number. -/
theorem cast_wordFloors (d b : ℕ) (words : List (List ℕ × ℕ)) :
    ((wordFloors d b words).val : ℝ) =
      (words.map fun p => (p.2 : ℝ) * (p.1.map fun r => (Dense.floorWidth d b r : ℝ)).sum).sum := by
  induction words with
  | nil => simp [wordFloors, NQ.val, NQ.den]
  | cons p ps ih =>
    rw [wordFloors, NQ.val_add, NQ.val_nsmul, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
      cast_floorSum, ih, List.map_cons, List.sum_cons]

/-- `weight` adds the multiplier numerators, as a real number. -/
theorem cast_weight (words : List (List ℕ × ℕ)) :
    ((weight words : ℕ) : ℝ) = (words.map Prod.snd).sum := by
  rw [weight_eq, Nat.cast_list_sum, List.map_map]

/-- The value of `anchor`. -/
theorem val_anchor : anchor.val = Dense.anchor := by
  rw [anchor, NQ.val_ofFrac _ (by norm_num), Dense.anchor]
  norm_num

/-- The value of `budget`. -/
theorem val_budget (d : ℕ) : (budget d).val = d * benchmark + zeroLoss := by
  rw [budget, NQ.val_add, NQ.val_nsmul, NQ.val_ofFrac _ (by norm_num),
    NQ.val_ofFrac _ (by norm_num), benchmark, zeroLoss]
  norm_num

/-- The value of `wordBound` at the two orders. -/
theorem val_wordBound {d : ℕ} (hd : d = 11 ∨ d = 22) : (wordBound d).val = 1 - conductor d := by
  rcases hd with rfl | rfl
  · rw [show wordBound 11 = NQ.ofFrac 59 63 from rfl, NQ.val_ofFrac _ (by norm_num), conductor]
    norm_num
  · rw [show wordBound 22 = NQ.ofFrac 83 85 from rfl, NQ.val_ofFrac _ (by norm_num), conductor]
    norm_num

/-- The value of `lateWidth`. -/
theorem val_lateWidth (d : ℕ) (E : List ℕ) :
    (lateWidth d E).val = if lateEleven d E = true then 4 / 63 - conductor 22 else 0 := by
  rw [lateWidth]
  cases lateEleven d E
  · simp [NQ.val, NQ.den]
  · rw [Bool.cond_true, ite_eq_left rfl, NQ.val_ofFrac _ (by norm_num), conductor]
    norm_num

end Kernel

/-- `Nat.beq` is false exactly on distinct numbers. -/
theorem natBeq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b :=
  ⟨Nat.ne_of_beq_eq_false, fun h => by
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h⟩

/-- Two increasing lists with the same elements are equal. -/
theorem eq_of_toFinset_eq {l l' : List ℕ} (hl : l.Pairwise (· < ·)) (hl' : l'.Pairwise (· < ·))
    (h : l.toFinset = l'.toFinset) : l = l' :=
  hl.sortedLT.eq_of_mem_iff hl'.sortedLT fun x => by
    rw [← List.mem_toFinset, h, List.mem_toFinset]

/-- The increasing list of a support. -/
theorem sort_pairwise (E : Finset ℕ) : (E.sort (· ≤ ·)).Pairwise (· < ·) :=
  (Finset.sortedLT_sort E).pairwise

/-- `exceptional` on the increasing list of a support detects `Exceptional`. -/
theorem exceptional_of_sort {d : ℕ} {E : Finset ℕ}
    (h : Kernel.exceptional d (E.sort (· ≤ ·)) = true) : Exceptional d E := by
  rw [Kernel.exceptional, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨hd, h | h⟩ := h
  · refine ⟨Nat.eq_of_beq_eq_true hd, Or.inl ?_⟩
    rw [← Finset.sort_toFinset E (· ≤ ·), h]
    rfl
  · refine ⟨Nat.eq_of_beq_eq_true hd, Or.inr ?_⟩
    rw [← Finset.sort_toFinset E (· ≤ ·), h]
    rfl

/-- `lateEleven` on the increasing list of a support decides `LateEleven`. -/
theorem lateEleven_sort {d : ℕ} {E : Finset ℕ} :
    Kernel.lateEleven d (E.sort (· ≤ ·)) = true ↔ LateEleven d E := by
  have key : ∀ l : List ℕ, l.Pairwise (· < ·) →
      (E.sort (· ≤ ·) = l ↔ E = l.toFinset) := fun l hl =>
    ⟨fun h => by rw [← Finset.sort_toFinset E (· ≤ ·), h],
      fun h => eq_of_toFinset_eq (sort_pairwise E) hl (by rw [Finset.sort_toFinset E (· ≤ ·), h])⟩
  rw [Kernel.lateEleven, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    beq_iff_eq, beq_iff_eq, beq_iff_eq, beq_iff_eq, key _ (by decide), key _ (by decide),
    key _ (by decide), key _ (by decide), LateEleven]
  constructor
  · rintro ⟨hd, h⟩
    exact ⟨Nat.eq_of_beq_eq_true hd, by simpa [or_assoc] using h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by simpa [or_assoc] using h⟩

/-- The word labels of the increasing list of a support are its `wordLabels`. -/
theorem labels_toFinset (d : ℕ) (E : Finset ℕ) :
    (Kernel.labels d (E.sort (· ≤ ·))).toFinset = wordLabels d E := by
  classical
  rw [Kernel.labels, wordLabels]
  by_cases h : LateEleven d E
  · rw [lateEleven_sort.mpr h, Bool.cond_true, ite_eq_left h]
    ext r
    simp [natBeq_false_iff, and_comm]
  · rw [show Kernel.lateEleven d (E.sort (· ≤ ·)) = false by
      simpa using mt lateEleven_sort.mp h, Bool.cond_false, ite_eq_right h,
      Finset.sort_toFinset]

/-- The word labels of the increasing list of a support have no repeats. -/
theorem labels_nodup (d : ℕ) (E : Finset ℕ) : (Kernel.labels d (E.sort (· ≤ ·))).Nodup := by
  rw [Kernel.labels]
  cases Kernel.lateEleven d (E.sort (· ≤ ·))
  · exact Finset.sort_nodup _ _
  · exact (Finset.sort_nodup _ _).filter _

/-- The word labels of the increasing list of a support belong to it. -/
theorem labels_subset (d : ℕ) (E : Finset ℕ) {r : ℕ} (hr : r ∈ Kernel.labels d (E.sort (· ≤ ·))) :
    r ∈ E.sort (· ≤ ·) := by
  rw [Kernel.labels] at hr
  cases h : Kernel.lateEleven d (E.sort (· ≤ ·)) <;> rw [h] at hr
  · exact hr
  · exact List.mem_of_mem_filter hr

/-- A sum over a list of a difference is the difference of the sums. -/
theorem sum_map_sub (c : List ℕ) (f g : ℕ → ℝ) :
    (c.map fun r => f r - g r).sum = (c.map f).sum - (c.map g).sum := by
  induction c with
  | nil => simp
  | cons r c ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- A sum over the labels of a word is a sum over any set of labels that contains them,
weighted by multiplicity. -/
theorem sum_map_eq_sum_count {c : List ℕ} {L : Finset ℕ} (hc : ∀ r ∈ c, r ∈ L) (f : ℕ → ℝ) :
    (c.map f).sum = ∑ r ∈ L, (c.count r : ℝ) * f r := by
  classical
  rw [Finset.sum_list_map_count c f]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (fun r hr => hc r (List.mem_toFinset.mp hr)) fun r _ hr => ?_
  rw [List.count_eq_zero_of_not_mem (by simpa using hr), Nat.cast_zero, zero_mul]

/-- The weighted word sums of the certificate exchange into the loads of the labels. -/
theorem sum_words_eq_sum_load {L : Finset ℕ} (g : ℕ → ℝ) :
    ∀ words : List (List ℕ × ℕ),
      (words.map fun p => (p.2 : ℝ) * ∑ r ∈ L, (p.1.count r : ℝ) * g r).sum =
        ∑ r ∈ L, (Kernel.load r words : ℝ) * g r
  | [] => by simp [Kernel.load]
  | p :: ps => by
    rw [List.map_cons, List.sum_cons, sum_words_eq_sum_load g ps, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Kernel.load, Nat.add_eq, Nat.mul_eq, Kernel.count_eq]
    push_cast
    ring

/-- The dual certificate: words over `L` with multipliers `a / scale` that load each label
of `L` at most once bound the total excess of the widths over their floors from below. -/
theorem words_le_excess {L : Finset ℕ} {w lo : ℕ → ℝ} {T : ℝ} (hlo : ∀ r ∈ L, lo r ≤ w r)
    {words : List (List ℕ × ℕ)} {scale : ℕ} (hsub : ∀ p ∈ words, ∀ r ∈ p.1, r ∈ L)
    (hT : ∀ p ∈ words, T ≤ (p.1.map w).sum)
    (hload : ∀ r ∈ L, (Kernel.load r words : ℝ) ≤ scale) :
    (words.map fun p => (p.2 : ℝ) * (T - (p.1.map lo).sum)).sum ≤
      scale * ∑ r ∈ L, (w r - lo r) := by
  calc (words.map fun p => (p.2 : ℝ) * (T - (p.1.map lo).sum)).sum
      ≤ (words.map fun p => (p.2 : ℝ) * ∑ r ∈ L, (p.1.count r : ℝ) * (w r - lo r)).sum := by
        refine List.sum_le_sum fun p hp => ?_
        rw [← sum_map_eq_sum_count (hsub p hp), sum_map_sub]
        have := hT p hp
        gcongr
    _ = ∑ r ∈ L, (Kernel.load r words : ℝ) * (w r - lo r) := sum_words_eq_sum_load _ words
    _ ≤ ∑ r ∈ L, (scale : ℝ) * (w r - lo r) :=
        Finset.sum_le_sum fun r hr =>
          mul_le_mul_of_nonneg_right (hload r hr) (sub_nonneg.mpr (hlo r hr))
    _ = scale * ∑ r ∈ L, (w r - lo r) := by rw [Finset.mul_sum]

/-- Weighted sums split over a difference. -/
theorem sum_mul_sub (T : ℝ) (X : List ℕ × ℕ → ℝ) :
    ∀ words : List (List ℕ × ℕ),
      (words.map fun p => (p.2 : ℝ) * (T - X p)).sum =
        ((words.map Prod.snd).sum : ℝ) * T - (words.map fun p => (p.2 : ℝ) * X p).sum
  | [] => by simp
  | p :: ps => by
    simp only [List.map_cons, List.sum_cons, sum_mul_sub T X ps]
    push_cast
    ring

open Kernel in
/-- A certificate that passes `certOK` for the increasing list of a support that is not
exceptional proves `DenseCap` for the support, at the two orders. -/
theorem certOK_sound {d b : ℕ} (hd : d = 11 ∨ d = 22) {c : Cert} (h : certOK d b c = true)
    {E : Finset ℕ} (hE : E.sort (· ≤ ·) = c.support) (hex : ¬Exceptional d E) :
    DenseCap d b E := by
  classical
  have hd0 : (0 : ℝ) < d := by rcases hd with rfl | rfl <;> norm_num
  rw [certOK, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (exceptional_of_sort (hE ▸ h)) hex
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, mem_iff] at h
  obtain ⟨⟨⟨hscale, hwords⟩, hloads⟩, hineq⟩ := h
  rw [← hE] at hwords hloads hineq
  set L := wordLabels d E
  set ls := labels d (E.sort (· ≤ ·))
  have hls : ls.toFinset = L := labels_toFinset d E
  intro w ⟨hfloor, hword, hlate⟩
  -- Each word of the certificate is a word over `L` that hits the target.
  have hsub : ∀ p ∈ c.words, ∀ r ∈ p.1, r ∈ L := fun p hp r hr => by
    rw [← hls, List.mem_toFinset]
    exact (hwords p hp).1 r hr
  have hT : ∀ p ∈ c.words, ((1 - conductor d : ℚ) : ℝ) ≤ (p.1.map w).sum := by
    intro p hp
    have hcount := hword (fun r => p.1.count r) (by
      have hsum : ∑ r ∈ L, p.1.count r * r = p.1.sum := by
        rw [Finset.sum_list_count_of_subset p.1 L fun r hr => hsub p hp r (by simpa using hr)]
        simp only [smul_eq_mul]
      rw [hsum, ← sum_eq]
      exact Nat.eq_of_beq_eq_true (hwords p hp).2)
    rwa [← sum_map_eq_sum_count (hsub p hp)] at hcount
  have hload : ∀ r ∈ L, (load r c.words : ℝ) ≤ c.scale := fun r hr => by
    have hr' : r ∈ E.sort (· ≤ ·) := by
      rw [← hls, List.mem_toFinset] at hr
      exact labels_subset d E hr
    exact_mod_cast hloads r hr'
  have hlp := words_le_excess (lo := fun r => (Dense.floorWidth d b r : ℝ)) hfloor hsub hT hload
  -- The kernel inequality, as a statement about reals.
  rw [NQ.le_iff, NQ.val_add, NQ.val_add, NQ.val_nsmul, NQ.val_nsmul, NQ.val_nsmul,
    NQ.val_add, NQ.val_add, val_anchor, val_budget, val_lateWidth, val_wordBound hd,
    Nat.mul_eq, Finset.length_sort] at hineq
  have hR := (Rat.cast_le (K := ℝ)).mpr hineq
  push_cast at hR
  rw [cast_wordFloors, cast_floorSum, cast_weight, ← List.sum_toFinset _ (labels_nodup d E),
    hls] at hR
  rw [sum_mul_sub, Finset.sum_sub_distrib] at hlp
  -- Split the support into the word labels and, at a late-eleven support, label 11.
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
  have key : (c.scale : ℝ) * (((E.card : ℝ) + 1) * Dense.anchor) ≤
      c.scale * ((d * benchmark + zeroLoss : ℚ) + ∑ r ∈ E, w r) := by
    push_cast
    linarith
  have hfinal := le_of_mul_le_mul_left key hscale'
  rw [div_le_iff₀ hd0]
  push_cast at hfinal ⊢
  linarith

/-- Levels that start at the empty support and each grow to the next contain every
admissible support of `d` with labels in `(0, d)`, as an increasing list. -/
theorem mem_levels {d b : ℕ} (L : ℕ → List (List ℕ)) (h0 : L 0 = [[]])
    (hgrow : ∀ k, Kernel.grow d b (L k) = L (k + 1)) :
    ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ x ∈ l, 0 < x ∧ x < d) →
      (∀ x ∈ 0 :: l, ∀ y ∈ 0 :: l, ∀ z ∈ 0 :: l, (x + y + z) % d ≠ b) → l ∈ L l.length := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _ _ _; simp [h0]
  | append_singleton l r ih =>
    intro hsorted hrange hadm
    rw [List.pairwise_append] at hsorted
    have hlt : ∀ x ∈ l, x < r := fun x hx => hsorted.2.2 x hx r (by simp)
    have hr := hrange r (by simp)
    have hl := ih hsorted.1 (fun x hx => hrange x (by simp [hx])) fun x hx y hy z hz =>
      hadm x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto) z (by simp at hz ⊢; tauto)
    rw [List.length_append, List.length_singleton, ← hgrow, Kernel.grow, List.mem_flatMap]
    refine ⟨l, hl, List.mem_filterMap.mpr ⟨r, ?_, ?_⟩⟩
    · have := Kernel.next_le hr.1 hlt
      rw [List.mem_range'_1, Nat.sub_eq]
      omega
    · have hext : Kernel.extendsOK d b l r = true := by
        rw [Kernel.extendsOK, List.all_eq_true]
        intro x hx
        rw [List.all_eq_true]
        intro y hy
        rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.add_eq, Nat.add_eq]
        intro hb
        exact hadm x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto) r (by simp)
          (Nat.eq_of_beq_eq_true hb)
      rw [hext, Bool.cond_true]

/-- Levels of certificates that start at the empty support, grow each to the next, and all
pass `certOK` prove `DenseCap` for every admissible support of `d` with labels in `(0, d)`
that is not exceptional, at the two orders. -/
theorem denseCap_of_levels {d b : ℕ} (hd : d = 11 ∨ d = 22) (L : ℕ → List Cert)
    (h0 : (L 0).map Cert.support = [[]])
    (hgrow : ∀ k, Kernel.grow d b ((L k).map Cert.support) = (L (k + 1)).map Cert.support)
    (hok : ∀ k, (L k).all (certOK d b) = true) {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 d)
    (hadm : Admissible d b E) (hex : ¬Exceptional d E) : DenseCap d b E := by
  classical
  have hmem := mem_levels (fun k => (L k).map Cert.support) h0 hgrow (E.sort (· ≤ ·))
    (sort_pairwise E)
    (fun x hx => Finset.mem_Ioo.mp (hE (Finset.mem_sort _ |>.mp hx)))
    (fun x hx y hy z hz => hadm x (by simpa [Finset.mem_sort] using hx)
      y (by simpa [Finset.mem_sort] using hy) z (by simpa [Finset.mem_sort] using hz))
  obtain ⟨c, hc, hsupp⟩ := List.mem_map.mp hmem
  exact certOK_sound hd (List.all_eq_true.mp (hok _) c hc) hsupp.symm hex

end Erdos361.Certificates.Dense
