module

public import Erdos361.Exact.TwoBandDefs
import all Erdos361.Exact.TwoSevenths
import all Erdos361.Exact.FifthIntervals
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr

/-!
# Truncating the two bands at order seven

When the second band loses z sites, the first few small integers can
be adjoined to the two bands. At the reflection we simply trim the
five-band construction.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private def twoBandSet (N U V p e : ℕ) : Finset ℕ :=
  Icc 1 e ∪ Icc (U - 1) (V + 1) ∪ Icc (2 * U + p) N

private def twoBandLabel (U p e x : ℕ) : ℕ :=
  if x ≤ e then 0 else twoSeventhsLabel U p x

/-- The new initial segment has label zero. The lower endpoint losses
of the two remaining bands still force the label sum below eight. -/
private theorem two_band_label_le {U V p e N : ℕ} {B : Finset ℕ}
    (hn : 7 * V = 8 * U + 4 * p) (hp : p ≤ 1)
    (hB : B ⊆ twoBandSet N U V p e) (hs : ∑ x ∈ B, x = 7 * V) :
    ∑ x ∈ B, twoBandLabel U p e x ≤ 7 := by
  have hterm (x : ℕ) (hx : x ∈ B) :
      twoBandLabel U p e x * (2 * U + 1 + 2 * p) ≤ 2 * x +
        (if x = U - 1 then 3 + 2 * p else 0) + (if x = U then 1 + 2 * p else 0) +
        (if x = U + 1 then p else 0) + (if x = 2 * U + p then 2 + 2 * p else 0) +
        (if x = 2 * U + p + 1 then 2 * p else 0) := by
    have h := hB hx
    simp only [twoBandSet, mem_union, mem_Icc] at h
    unfold twoBandLabel
    split
    · simp only [zero_mul, Nat.zero_le]
    · unfold twoSeventhsLabel
      grind (splits := 16) only
  have h := sum_le_sum hterm
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum B (fun x => x) 2, sum_ite_eq', hs] at h
  have h' : (∑ x ∈ B, twoBandLabel U p e x) * (2 * U + 1 + 2 * p) ≤
      2 * (7 * V) + (3 + 2 * p) + (1 + 2 * p) + p + (2 + 2 * p) + 2 * p := by
    apply h.trans
    gcongr <;> split <;> omega
  by_contra! hh
  have := Nat.mul_le_mul_right (2 * U + 1 + 2 * p) hh
  omega

/-- Compare with the label times V - d. Above that line there are at
most four sites in the first band and one in the truncated band. -/
private theorem two_band_avoids {U V p e N d z : ℕ} (hn : 7 * V = 8 * U + 4 * p)
    (hp : p ≤ 1) (hU : 12 ≤ U) (hz : N + z = 2 * V)
    (hd : d ≤ 3) (hshort : 2 * d ≤ z + 1)
    (hcost : (e + 1) * e / 2 + (d + 1) + d + (d - 1) + (d - 2) + (2 * d - z) < 7 * d) :
    Avoids (twoBandSet N U V p e) (7 * V) := by
  intro B hB hs
  have hsub := mem_powerset.mp hB
  have hterm (x : ℕ) (hx : x ∈ B) :
      x ≤ twoBandLabel U p e x * (V - d) + (if x ≤ e then x else 0) +
        (if x = V + 1 then d + 1 else 0) + (if x = V then d else 0) +
        (if x = V - 1 then d - 1 else 0) + (if x = V - 2 then d - 2 else 0) +
        (if x = N then 2 * d - z else 0) := by
    have h := hsub hx
    simp only [twoBandSet, mem_union, mem_Icc] at h
    unfold twoBandLabel
    split
    · omega
    · unfold twoSeventhsLabel
      split
      · rw [one_mul]
        grind (splits := 12) only
      · by_cases hxN : x = N
        · rw [ite_eq_left hxN]
          omega
        · omega
  have hlow : B.filter (· ≤ e) ⊆ range (e + 1) := fun _ hx =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
  have hsmall := sum_le_sum_of_subset (f := fun x => x) hlow
  rw [sum_range_id, Nat.add_sub_cancel] at hsmall
  have h := sum_le_sum hterm
  simp only [sum_add_distrib, ← sum_mul, sum_ite_eq', hs] at h
  rw [← sum_filter] at h
  have h' : 7 * V ≤ 7 * (V - d) + (e + 1) * e / 2 +
      (d + 1) + d + (d - 1) + (d - 2) + (2 * d - z) := by
    apply h.trans
    gcongr
    · exact two_band_label_le hn hp hsub hs
    all_goals split <;> omega
  omega

/-- Below twice the seventh, adjoin one, two, three or four small
terms, according to the deficit in the second band. -/
private theorem two_band_truncated {U V p N : ℕ} (hn : 7 * V = 8 * U + 4 * p)
    (hp : p ≤ 1) (hU : 12 ≤ U) (hl : 2 * U + p ≤ N) (hu : N < 2 * V) :
    let z := 2 * V - N
    3 * (V - U) - p + (if z ≤ 3 then 4 else if z ≤ 5 then 7 else 8) -
      (if z ≤ 3 then 0 else z) ≤ intervalMaximumSize N (7 * V) := by
  let z := 2 * V - N
  let e := if z = 1 then 1 else if z = 2 then 2 else if z ≤ 5 then 3 else 4
  let d := if z ≤ 2 then 1 else if z ≤ 5 then 2 else 3
  have hz : N + z = 2 * V := by unfold z; omega
  have he : e ≤ 4 := by unfold e; split_ifs <;> omega
  have ha := two_band_avoids (e := e) (d := d) hn hp hU hz
    (by unfold d; split_ifs <;> omega) (by unfold d; split_ifs <;> omega)
    (by unfold e d; split_ifs <;> omega)
  obtain ⟨h₁, hc₁⟩ := two_sevenths_append (B := Icc 1 e) (a := e)
    (b := U - 1) (c := V + 1) Subset.rfl (by omega) (by omega)
  obtain ⟨h₂, hc₂⟩ := two_sevenths_append h₁ (by omega : V + 1 < 2 * U + p) hl
  have h := le_intervalMaximumSize h₂ ha
  rw [hc₂, hc₁, Nat.card_Icc] at h
  unfold e at h
  dsimp only
  split_ifs at h ⊢ <;> omega

/-- The two-band lower bound, including all integer deficits. -/
theorem two_band_low_lower {n N : ℕ} (hd : 420 ∣ n) (hn : 10 ^ 18 ≤ n)
    (hl : 282 * n ≤ 1000 * N) (_hu : 1000 * N ≤ 300 * n) :
    twoBandLow N n ≤ intervalMaximumSize N n := by
  obtain ⟨w, rfl⟩ := hd
  unfold twoBandLow
  rw [show 420 * w / 7 = 60 * w by omega, show 420 * w = 7 * (60 * w) by omega]
  have hp : w % 2 = 0 ∨ w % 2 = 1 := by omega
  have he : (3 * (7 * (60 * w)) + 55) / 56 = 3 * (60 * w - 420 * w / 8) - w % 2 := by
    rcases hp with hp | hp <;> omega
  rw [he]
  by_cases h : 2 * (60 * w) ≤ N
  · simpa only [Nat.sub_eq_zero_of_le h, Nat.zero_le, ite_true, Nat.sub_zero] using
      two_sevenths_lower_near (U := 420 * w / 8) (V := 60 * w) (p := w % 2)
        (by omega) (by omega) (by omega) h
  exact two_band_truncated (U := 420 * w / 8) (V := 60 * w) (p := w % 2)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Trim the five bands at the reflected cutoff. -/
theorem two_band_high_lower {n N : ℕ} (hd : 420 ∣ n) (hn : 10 ^ 18 ≤ n)
    (_hl : 282 * n ≤ 1000 * N) (hu : 1000 * N ≤ 300 * n) :
    twoBandHigh N n ≤ intervalMaximumSize (n - N - 1) n := by
  obtain ⟨w, rfl⟩ := hd
  have h := two_sevenths_high_lower_near (U := 420 * w / 8) (V := 60 * w) (p := w % 2)
    (by omega) (by omega) (by omega) le_rfl
  have ht := h.trans (fifth_trim (N := 420 * w - N - 1))
  rw [show 7 * (60 * w) = 420 * w by omega] at ht
  unfold twoBandHigh
  have hp : w % 2 = 0 ∨ w % 2 = 1 := by omega
  rcases hp with hp | hp <;> omega

end Erdos361.Reciprocal
