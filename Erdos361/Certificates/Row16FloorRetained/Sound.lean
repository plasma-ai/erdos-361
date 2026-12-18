module

public import Erdos361.Certificates.Row16FloorRetained.Checker
import Erdos361.Certificates.Dense.Sound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the late retained-prefix word packings -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row16FloorRetained

open Dense.Kernel (load mem_iff sum_eq)

/-- The checked word costs force the admissible total width. -/
def Cap (d b : ℕ) (E : Finset ℕ) : Prop :=
  ∀ {s : ℝ}, 8 / 27 ≤ s → s ≤ 19 / 60 →
    ∀ {w : ℕ → ℝ}, (∀ r ∈ E, 0 ≤ w r) →
      (∀ word : List ℕ, (∀ r ∈ word, r ∈ E) → word.sum % d = b →
        1 - 3 / (5 * (d : ℝ)) ≤ (word.map w).sum) →
      (d = 14 → 7 ∈ E → 1 / 14 ≤ w 7) →
      ((E.card : ℝ) + 1) * s - ∑ r ∈ E, w r ≤ (d : ℝ) * ((2 * s - 1 / 6) / 7)

private theorem cast_targetBudget {d : ℕ} (hd : 0 < d) :
    (((NQ.ofNat 1).tsub (NQ.ofFrac 3 (5 * d))).val : ℝ) = 1 - 3 / (5 * (d : ℝ)) := by
  have hD : 0 < 5 * d := Nat.mul_pos (by decide) hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlin : 0 ≤ 1 - 3 / (5 * (d : ℝ)) := by
    apply sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr _)
    linarith only [hd']
  simp [NQ.val_tsub, NQ.val_ofNat, NQ.val_ofFrac _ hD, Rat.cast_max, max_eq_left hlin]

private theorem cast_penalty (d : ℕ) (p : Packing) :
    ((penalty d p).val : ℝ) =
      (p.words.map fun r => (r.2 : ℝ) * ((wordBudget d r.1).val : ℝ)).sum / (p.scale : ℝ) := by
  rw [penalty, NQ.val_divNat, Rat.cast_div, Rat.cast_natCast]
  congr 1
  induction p.words with
  | nil => simp [NQ.val_ofNat]
  | cons r rest ih =>
    simp only [List.map_cons, List.foldr_cons, NQ.val_add, NQ.val_nsmul, Rat.cast_add,
      Rat.cast_mul, Rat.cast_natCast, List.sum_cons, ih]

private theorem corner_sound {d k : ℕ} {g q : NQ} (h : endpointOK d k g q = true) :
    ((k : ℝ) + 1) * (q.val : ℝ) + (d : ℝ) / 42 <
      (2 * (d : ℝ) / 7) * (q.val : ℝ) + (g.val : ℝ) := by
  rw [endpointOK, NQ.lt_iff] at h
  simp only [NQ.val_add, NQ.val_mul, NQ.val_nsmul, NQ.val_ofFrac _ (by decide : 0 < 7),
    NQ.val_ofFrac _ (by decide : 0 < 42)] at h
  have hR := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hR
  exact hR

private theorem packing_sound {d b : ℕ} {E : List ℕ} {p : Packing} (hd : 0 < d)
    (hE : E.Nodup) (h : packingOK d b E p = true) : Cap d b E.toFinset := by
  intro s hs₀ hs₁ w hw hword h7
  simp only [packingOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hscale, hwords⟩, hloads⟩, hlow⟩, hhigh⟩ := h
  have hP : (0 : ℝ) < p.scale := by exact_mod_cast hscale
  have hsub (r : List ℕ × ℕ) (hr : r ∈ p.words) : ∀ x ∈ r.1, x ∈ E.toFinset := by
    intro x hx
    apply List.mem_toFinset.mpr
    exact (mem_iff x E).mp ((hwords r hr).1 x hx)
  have hcost (r : List ℕ × ℕ) (hr : r ∈ p.words) : (wordBudget d r.1).val ≤ (r.1.map w).sum := by
    by_cases ht : exceptionalWord d r.1 = true
    · have heq := ht
      simp only [exceptionalWord, Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨hd', he⟩ := heq
      rw [wordBudget, ite_eq_left ht, he, List.map_singleton, List.sum_singleton]
      norm_num [NQ.val_ofFrac _ (by decide : 0 < 14)]
      exact h7 hd' (hsub r hr 7 (by simp [he]))
    · have ht' : exceptionalWord d r.1 = false := Bool.eq_false_iff.mpr ht
      have hh := (hwords r hr).2
      rw [ht', Bool.false_or] at hh
      rw [wordBudget, ite_eq_right ht, cast_targetBudget hd]
      exact hword r.1 (hsub r hr) (by simpa only [sum_eq] using Nat.eq_of_beq_eq_true hh)
  have hG : ((penalty d p).val : ℝ) ≤ ∑ r ∈ E.toFinset, w r := by
    rw [cast_penalty, div_le_iff₀ hP]
    calc
      _ ≤ (p.words.map fun p => (p.2 : ℝ) * (p.1.map w).sum).sum :=
        List.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hcost r hr) (Nat.cast_nonneg _)
      _ = ∑ r ∈ E.toFinset, (load r p.words : ℝ) * w r := by
        rw [← Dense.sum_words_eq_sum_load (L := E.toFinset) w]
        apply congrArg List.sum
        apply List.map_congr_left
        intro r hr
        rw [Dense.sum_map_eq_sum_count (hsub r hr)]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun r hr => by
          rw [mul_comm (w r)]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hloads r (List.mem_toFinset.mp hr))) (hw r hr)
  have hL := corner_sound hlow
  have hH := corner_sound hhigh
  have hLcast : ((NQ.ofFrac 8 27).val : ℝ) = 8 / 27 := by norm_num [NQ.val, NQ.ofFrac, NQ.den]
  have hHcast : ((NQ.ofFrac 19 60).val : ℝ) = 19 / 60 := by norm_num [NQ.val, NQ.ofFrac, NQ.den]
  rw [hLcast] at hL
  rw [hHcast] at hH
  rw [List.toFinset_card_of_nodup hE]
  rcases le_total 0 ((E.length : ℝ) + 1 - 2 * d / 7) with hc | hc
  · nlinarith only [hG, hH, mul_le_mul_of_nonneg_left hs₁ hc]
  · nlinarith only [hG, hL, mul_le_mul_of_nonpos_left hs₀ hc]

/-- Each entry of a validated list has the certified cost bound. -/
theorem checkRows_sound {d b : ℕ} (hd : 0 < d) {supports : List (List ℕ)} {packs : List Packing}
    (h : checkRows d b supports packs = true) {E : List ℕ} (hE : E ∈ supports) (hN : E.Nodup) :
    Cap d b E.toFinset := by
  induction supports generalizing packs with
  | nil => simp at hE
  | cons row tail ih =>
    cases packs with
    | nil => simp [checkRows] at h
    | cons p rest =>
      obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hE with rfl | hE
      · exact packing_sound hd hN hp
      · exact ih ht hE

end Erdos361.Certificates.Row16FloorRetained
