module

public import Erdos361.Exact.FourthProfileLiteralDefs
public import Erdos361.Certificates.LiteralConductor.Sound
import all Erdos361.Certificates.LiteralConductor.Sound
import Erdos361.Certificates.Dense.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equality in a literal conductor dual -/

@[expose] public section

namespace Erdos361.Certificates.LiteralConductor

open Dense.Kernel (load sum)

private theorem literal_tight_term {f g : Term → ℝ} {ts : List Term}
    (h : ∀ t ∈ ts, f t ≤ g t) (he : (ts.map f).sum = (ts.map g).sum) :
    ∀ t ∈ ts, f t = g t := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    have ha := h a (by simp)
    have ht : ∀ t ∈ ts, f t ≤ g t := fun t hh => h t (List.mem_cons_of_mem a hh)
    have hs := List.sum_le_sum ht
    simp only [List.map_cons, List.sum_cons] at he
    intro t hmem
    rcases List.mem_cons.mp hmem with rfl | hn
    · linarith
    exact ih ht (by linarith) t hn

/-- Saturation forces a full label whose multiples include nine.
A strict rational cost or a strict load on the support would leave slack. -/
theorem literal_tight_site {d b : ℕ} {c : Cert} {g : ℕ → ℝ}
    (hc : certOK d b c = true) (ht : literalTight d c = true)
    (hw : WordBounds d b c.support g) (hp : ∀ r ∈ c.support, 0 < g r)
    (hm : (d : ℝ) / 30 ≤ ∑ r ∈ (0 :: c.support).toFinset, g r) :
    ∃ r k : ℕ, g r = 7 / 30 ∧ k * r % d = 9 % d := by
  simp only [certOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, Nat.mul_eq] at hc
  obtain ⟨⟨⟨⟨hscale, _⟩, hterm⟩, hload⟩, hcost⟩ := hc
  let E := (0 :: c.support).toFinset
  let f (t : Term) := (t.weight : ℝ) * (t.labels.map g).sum
  let q (t : Term) := (t.weight : ℝ) * ((t.cap d : ℝ) / 120)
  let C := sum (c.terms.map fun t => Nat.mul t.weight (t.cap d))
  have hrow : ∀ t ∈ c.terms, f t ≤ q t := by
    intro t ht
    exact mul_le_mul_of_nonneg_left (term_sound hw (hterm t ht)).2 (Nat.cast_nonneg _)
  have hsum : ∑ r ∈ E, (load r c.words : ℝ) * g r = (c.terms.map f).sum := by
    rw [← Dense.sum_words_eq_sum_load, Cert.words, List.map_map]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    change (t.weight : ℝ) * (∑ r ∈ E, (t.labels.count r : ℝ) * g r) = _
    rw [← Dense.sum_map_eq_sum_count (term_sound hw (hterm t ht)).1]
  have hq : (c.terms.map q).sum = (C : ℝ) / 120 := by
    unfold q C
    rw [sumDiv, castCost]
  have hm' : (c.scale : ℝ) * (d / 30 : ℝ) ≤ ∑ r ∈ E, (c.scale : ℝ) * g r := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  have hweak (r : ℕ) (hr : r ∈ E) : (c.scale : ℝ) * g r ≤ (load r c.words : ℝ) * g r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hload r (List.mem_toFinset.mp hr)) (hw.nonneg r)
  have h₁ := Finset.sum_le_sum hweak
  have h₂ : (c.terms.map f).sum ≤ (c.terms.map q).sum := List.sum_le_sum hrow
  have h₃ : (C : ℝ) ≤ 4 * (d : ℝ) * c.scale := by exact_mod_cast hcost
  have he : (c.terms.map f).sum = (c.terms.map q).sum := by linarith
  simp only [literalTight, Bool.or_eq_true, Nat.blt_eq, List.any_eq_true, Nat.mul_eq] at ht
  rcases ht with (hs | ⟨t, hmem, ht⟩) | ⟨r, hr, hs⟩
  · have hlt : (C : ℝ) < 4 * (d : ℝ) * c.scale := by exact_mod_cast hs
    linarith
  · have hfull := literal_tight_term hrow he t hmem
    unfold generatesNine at ht
    split at ht
    · rename_i r hk hw'
      simp only [Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, Nat.beq_eq, Nat.mul_eq] at ht
      obtain ⟨hwgt, k, _, hmod⟩ := ht
      refine ⟨r, k, ?_, hmod⟩
      have hwt : 0 < (t.weight : ℝ) := by exact_mod_cast hwgt
      have h := mul_left_cancel₀ hwt.ne' (show (t.weight : ℝ) * (t.labels.map g).sum =
        (t.weight : ℝ) * ((t.cap d : ℝ) / 120) from hfull)
      norm_num [Term.labels, Term.cap, hk, hw'] at h
      exact h
    · contradiction
  · have hr' : r ∈ E := List.mem_toFinset.mpr (List.mem_cons_of_mem _ hr)
    have hlt := Finset.sum_lt_sum hweak ⟨r, hr', mul_lt_mul_of_pos_right
      (by exact_mod_cast hs) (hp r hr)⟩
    linarith

end Erdos361.Certificates.LiteralConductor
