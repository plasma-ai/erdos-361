module

public import Erdos361.Certificates.Row16FloorRetained.Cover
import all Erdos361.Certificates.Row16FloorRetained.Sound
import Erdos361.Certificates.Row16FloorRetained.Data
import Erdos361.Certificates.Row17Dense.Sound
import Erdos361.Certificates.Dense.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict width bounds for the retained prefix on the order-seven ramp

Both endpoint checks in every packing are strict. The same word loads
therefore bound the total width strictly throughout the cutoff interval.
-/

@[expose] public section

namespace Erdos361.Certificates.Row16FloorRetained

open Dense.Kernel (load mem_iff sum_eq)

def StrictCap (d b : ℕ) (E : Finset ℕ) : Prop :=
  ∀ {s : ℝ}, 8 / 27 ≤ s → s ≤ 19 / 60 →
    ∀ {w : ℕ → ℝ}, (∀ r ∈ E, 0 ≤ w r) →
      (∀ word : List ℕ, (∀ r ∈ word, r ∈ E) → word.sum % d = b →
        1 - 3 / (5 * (d : ℝ)) ≤ (word.map w).sum) →
      (d = 14 → 7 ∈ E → 1 / 14 ≤ w 7) →
      ((E.card : ℝ) + 1) * s - ∑ r ∈ E, w r < (d : ℝ) * ((2 * s - 1 / 6) / 7)

private theorem packing_strict {d b : ℕ} {E : List ℕ} {p : Packing} (hd : 0 < d)
    (hE : E.Nodup) (h : packingOK d b E p = true) : StrictCap d b E.toFinset := by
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
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hloads r (List.mem_toFinset.mp hr))) (hw r hr)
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
private theorem checkRows_strict {d b : ℕ} (hd : 0 < d) {supports : List (List ℕ)}
    {packs : List Packing} (h : checkRows d b supports packs = true) {E : List ℕ}
    (hE : E ∈ supports) (hN : E.Nodup) : StrictCap d b E.toFinset := by
  induction supports generalizing packs with
  | nil => simp at hE
  | cons row tail ih =>
    cases packs with
    | nil => simp [checkRows] at h
    | cons p rest =>
      obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hE with rfl | hE
      · exact packing_strict hd hN hp
      · exact ih ht hE

/-- All admissible normalized supports satisfy the strict width bound. -/
theorem retained_strict {d b : ℕ} {E : Finset ℕ} (hT : Target d b)
    (hE : E ⊆ Finset.Ioo 0 d)
    (hpair : ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, (x + y) % d ≠ b)
    (htriple : tripleRequired d = true →
      ∀ x ∈ insert 0 E, ∀ y ∈ insert 0 E, ∀ z ∈ insert 0 E, (x + y + z) % d ≠ b) :
    StrictCap d b E := by
  classical
  let L := E.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := Dense.sort_pairwise E
  have htrans {r : ℕ} (hr : r ∈ 0 :: L) : r ∈ insert 0 E := by
    simpa only [L, List.mem_cons, Finset.mem_sort, Finset.mem_insert] using hr
  have hrange (r : ℕ) (hr : r ∈ L) : 0 < r ∧ r < d :=
    Finset.mem_Ioo.mp (hE (Finset.mem_sort _ |>.mp hr))
  have hgen := Row17Dense.mem_level L hsorted hrange
    (fun x hx y hy => hpair x (htrans hx) y (htrans hy))
  have hlen : L.length < d := by
    have hcard := Finset.card_le_card hE
    rw [Nat.card_Ioo] at hcard
    have hsize : L.length = E.card := by simp [L]
    have hd : 0 < d := by
      rcases hT with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    omega
  have hlevel : L ∈ eligible d b := by
    rw [eligible, List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨L.length, List.mem_range.mpr hlen, hgen⟩, ?_⟩
    cases h : tripleRequired d with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or, tripleOK, List.all_eq_true]
      intro x hx y hy z hz
      rw [Bool.not_eq_true', ← Bool.not_eq_true]
      intro hEq
      exact htriple h x (htrans hx) y (htrans hy) z (htrans hz) (Nat.eq_of_beq_eq_true hEq)
  have hL : L.toFinset = E := by simp [L]
  have hN : L.Nodup := Finset.sort_nodup _ _
  rw [← hL]
  rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact @checkRows_strict 8 4 (by decide) _ _ data8_ok L hlevel hN
  · exact @checkRows_strict 9 3 (by decide) _ _ data9_ok L hlevel hN
  · exact @checkRows_strict 11 1 (by decide) _ _ data11_ok L hlevel hN
  · exact @checkRows_strict 13 1 (by decide) _ _ data13_ok L hlevel hN
  · exact @checkRows_strict 14 2 (by decide) _ _ data14_ok L hlevel hN

end Erdos361.Certificates.Row16FloorRetained
