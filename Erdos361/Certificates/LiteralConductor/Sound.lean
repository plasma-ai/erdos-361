module

public import Erdos361.Certificates.LiteralConductor.Checker
import Erdos361.Certificates.Dense.Sound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Soundness of literal conductor width duals -/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

open Dense.Kernel (load mem sum mem_iff sum_eq)

/-- The width rows on natural representatives, which are convenient for the kernel data. -/
structure WordBounds (d b : ℕ) (E : List ℕ) (g : ℕ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ g r
  site : ∀ r, g r ≤ 7 / 30
  target : ∀ w : List ℕ, (∀ r ∈ w, r ∈ E) → 1 ≤ w.length → w.length ≤ 6 → w.sum % d = b →
    (w.map g).sum ≤ (w.length : ℝ) * (7 / 30) - 1 + literalCeilingQ d ∧
    (w.map g).sum + 2 * g 0 ≤ ((w.length : ℝ) + 2) * (7 / 30) - 1
  absent : ∀ w : List ℕ, (∀ r ∈ w, r ∈ E) →
    1 ≤ w.length → w.length ≤ 6 → w.sum % d ≠ b →
    w.sum % d ∉ 0 :: E → (w.map g).sum ≤ ((w.length : ℝ) - 1) * (7 / 30)

private theorem targetCap {d : ℕ} {t : Term} (hk : t.kind = .target) (hlen : 4 ≤ t.word.length) :
    (t.cap d : ℝ) / 120 = (t.word.length : ℝ) * (7 / 30) - 1 + literalCeilingQ d := by
  unfold Term.cap
  rw [hk, Nat.sub_eq, Nat.add_eq, Nat.mul_eq, literalCeilingQ]
  by_cases hd : d = 24
  · subst d
    simp only [Nat.beq_refl, Bool.cond_true]
    rw [Nat.cast_sub (by omega : 120 ≤ 28 * t.word.length + 15)]
    push_cast
    norm_num; ring
  · rw [ite_eq_right hd, show Nat.beq d 24 = false from Dense.natBeq_false_iff.mpr hd]
    simp only [Bool.cond_false]
    rw [Nat.cast_sub (by omega : 120 ≤ 28 * t.word.length + 28)]
    push_cast
    norm_num; ring

private theorem reflectionCap {d : ℕ} {t : Term} (hk : t.kind = .reflection)
    (hlen : 4 ≤ t.word.length) :
    (t.cap d : ℝ) / 120 = ((t.word.length : ℝ) + 2) * (7 / 30) - 1 := by
  simp only [Term.cap, hk, Nat.sub_eq, Nat.mul_eq, Nat.add_eq]
  rw [Nat.cast_sub (by omega : 120 ≤ 28 * (t.word.length + 2))]
  push_cast
  ring

private theorem absentCap {d : ℕ} {t : Term} (hk : t.kind = .absent) (hlen : 1 ≤ t.word.length) :
    (t.cap d : ℝ) / 120 = ((t.word.length : ℝ) - 1) * (7 / 30) := by
  simp only [Term.cap, hk, Nat.mul_eq, Nat.sub_eq]
  rw [Nat.cast_mul, Nat.cast_sub hlen]
  push_cast
  ring

private theorem term_sound {d b : ℕ} {E : List ℕ} {g : ℕ → ℝ} {t : Term}
    (hw : WordBounds d b E g) (ht : termOK d b E t = true) :
    (∀ r ∈ t.labels, r ∈ (0 :: E).toFinset) ∧ (t.labels.map g).sum ≤ (t.cap d : ℝ) / 120 := by
  cases hk : t.kind with
  | site =>
    simp only [termOK, hk, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, mem_iff] at ht
    have hs := List.length_eq_one_iff.mp ht.1
    obtain ⟨r, hr⟩ := hs
    constructor
    · intro r hr
      exact List.mem_toFinset.mpr (ht.2 r (by simpa [Term.labels, hk] using hr))
    · simp only [Term.labels, Term.cap, hk, hr, List.map_singleton, List.sum_singleton]
      exact (hw.site r).trans (by norm_num)
  | target =>
    simp only [termOK, hk, Bool.and_eq_true, List.all_eq_true, mem_iff, Nat.beq_eq, Nat.ble_eq,
      sum_eq] at ht
    obtain ⟨⟨⟨hE, hb⟩, hlo⟩, hhi⟩ := ht
    constructor
    · intro r hr
      apply List.mem_toFinset.mpr
      exact List.mem_cons_of_mem 0 (hE r (by simpa [Term.labels, hk] using hr))
    · simpa only [Term.labels, hk, targetCap hk hlo] using (hw.target _ hE (by omega) hhi hb).1
  | reflection =>
    simp only [termOK, hk, Bool.and_eq_true, List.all_eq_true, mem_iff, Nat.beq_eq, Nat.ble_eq,
      sum_eq] at ht
    obtain ⟨⟨⟨hE, hb⟩, hlo⟩, hhi⟩ := ht
    constructor
    · intro r hr
      simp only [Term.labels, hk, List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · simp
      · simp
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem 0 (hE r hr))
    · rw [reflectionCap hk hlo]
      have hbound := (hw.target _ hE (by omega) hhi hb).2
      simp only [Term.labels, hk, List.map_cons, List.sum_cons]
      linarith only [hbound]
  | absent =>
    simp only [termOK, hk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true_eq_eq_false,
      Dense.natBeq_false_iff, Nat.ble_eq, sum_eq, mem_iff] at ht
    obtain ⟨⟨⟨⟨hE, hb⟩, hfalse⟩, hlo⟩, hhi⟩ := ht
    have habs : t.word.sum % d ∉ 0 :: E := by
      intro hmem
      have hh := (mem_iff (Nat.mod t.word.sum d) (0 :: E)).mpr hmem
      rw [hh] at hfalse
      exact Bool.noConfusion hfalse
    constructor
    · intro r hr
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem 0 (hE r (by simpa [Term.labels, hk] using hr)))
    · simpa only [Term.labels, hk, absentCap hk hlo] using hw.absent _ hE hlo hhi hb habs

private theorem castCost (d : ℕ) (terms : List Term) :
    (sum (terms.map fun t => Nat.mul t.weight (t.cap d)) : ℝ) =
      (terms.map fun t => (t.weight : ℝ) * (t.cap d : ℝ)).sum := by
  induction terms with
  | nil => simp [sum]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, sum, Nat.add_eq, Nat.cast_add, ih]
    rw [Nat.mul_eq, Nat.cast_mul]

private theorem sumDiv (d : ℕ) (terms : List Term) :
    (terms.map fun t => (t.weight : ℝ) * ((t.cap d : ℝ) / 120)).sum =
      (terms.map fun t => (t.weight : ℝ) * (t.cap d : ℝ)).sum / 120 := by
  induction terms with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A checked dual bounds the width on its support and zero by `d/30`. -/
theorem certOK_sound {d b : ℕ} {c : Cert} {g : ℕ → ℝ}
    (hc : certOK d b c = true) (hw : WordBounds d b c.support g) :
    ∑ r ∈ (0 :: c.support).toFinset, g r ≤ (d : ℝ) / 30 := by
  simp only [certOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, Nat.mul_eq] at hc
  obtain ⟨⟨⟨⟨hscale, _⟩, hterm⟩, hload⟩, hcost⟩ := hc
  let E := (0 :: c.support).toFinset
  have hscale' : (0 : ℝ) < c.scale := by exact_mod_cast hscale
  have hcost' : (sum (c.terms.map fun t => Nat.mul t.weight (t.cap d)) : ℝ) ≤
      4 * (d : ℝ) * c.scale := by exact_mod_cast hcost
  apply le_of_mul_le_mul_left _ hscale'
  calc (c.scale : ℝ) * (∑ r ∈ E, g r) = ∑ r ∈ E, (c.scale : ℝ) * g r := Finset.mul_sum _ _ _
    _ ≤ ∑ r ∈ E, (load r c.words : ℝ) * g r := by
      refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (hw.nonneg r)
      exact_mod_cast hload r (List.mem_toFinset.mp hr)
    _ = (c.terms.map fun t => (t.weight : ℝ) * (∑ r ∈ E, (t.labels.count r : ℝ) * g r)).sum := by
      rw [← Dense.sum_words_eq_sum_load, Cert.words, List.map_map]
      rfl
    _ ≤ (c.terms.map fun t => (t.weight : ℝ) * ((t.cap d : ℝ) / 120)).sum := by
      refine List.sum_le_sum fun t ht => ?_
      obtain ⟨hsub, hrow⟩ := term_sound hw (hterm t ht)
      rw [← Dense.sum_map_eq_sum_count hsub]
      exact mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg _)
    _ ≤ (c.scale : ℝ) * ((d : ℝ) / 30) := by
      rw [sumDiv, ← castCost]
      exact (div_le_div_of_nonneg_right hcost' (by norm_num)).trans_eq (by ring)

end Erdos361.Certificates.LiteralConductor
