module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile
public import Erdos361.UpperBound.Rows.Row26.TripledRated
import all Erdos361.UpperBound.Rows.Row26.TripledEight
import all Erdos361.UpperBound.Rows.Row26.TripledRatedEight
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row20.SmallTripledEleven
import Erdos361.UpperBound.Rows.Row26.TripledRatedEightKernel
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A uniform gap for order eight at eleven thirty-sixths

In the thin case the two odd labels have small mass and label four
starts late. Thus label zero would have enough mass to force a tail.
The zero-tail comparison excludes this even with a small deficit.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared Row26

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s u : ℝ}

/-- If the zero class had no tail at height 9/50, packing the two
odd classes and the late class four would leave too little mass. -/
private theorem thirteen_thin_zero {cap : ℕ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 8 ∣ leastPositive (S n)) (ha : a ≤ 1 / 25)
    (hs : s = 11 / 36) (hm : 3 / 55 ≤ P s) (hus : u ≤ s)
    (hu₀ : 1 / 5 ≤ u) {r q : ZMod 8} (hr : (4 : ZMod 8) * r = 4) (hq : (4 : ZMod 8) * q = 4)
    (hne : r ≠ q) (hcomp : r + q ≠ 4) (hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4) {T V : ℕ → ℕ}
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hgap : ∀ᶠ n : ℕ in U, ⌊s * n⌋₊ + (T n + V n) ≤ n ∧ ⌊s * n⌋₊ + 2 * V n ≤ n)
    (htails : ∀ᶠ n : ℕ in U, ThinTailsAt (S n) n (T n) (V n) cap r q)
    (hlate : ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) ⌊s * n⌋₊ 8 4, V n ≤ z) :
    LabelTail U S 8 0 (9 / 50) := by
  by_contra hno
  have hs₀ : 3 / 10 < s := by linarith
  have hs₀' : (0 : ℝ) ≤ s := by linarith
  have hsupport : ∀ᶠ n : ℕ in U, ∀ z : ℕ, 1 ≤ z → z ≤ ⌊s * n⌋₊ → z ∈ S n →
      (z : ZMod 8) ∈ ({0, r, q, 4} : Finset (ZMod 8)) := by
    filter_upwards [hP.omits, hn, htails, hgap] with n hom hbn ht hg z _ hzT hzS
    rcases orderEight_fine_labels r q hr hq hne hcomp (z : ZMod 8) with hgood | hbad
    · exact hgood
    have hres : (n : ZMod 8) - ((1 : ℕ) : ZMod 8) * (z : ZMod 8) = 4 - z := by
      rw [hbn, Nat.cast_one, one_mul]
    have hsplit : (4 - (z : ZMod 8) ∈ ({2, 6} : Finset (ZMod 8))) ∨
        (4 - (z : ZMod 8) = r ∨ 4 - (z : ZMod 8) = q) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hbad
    rcases hsplit with heven | hodd
    · have h := lt_of_complement_tail (k := 1) (p := fun w : ZMod 8 => w ∈ ({2, 6} : Finset (ZMod 8)))
        hom hzS (hres ▸ heven) ht.even
      omega
    · have h := lt_of_complement_tail (k := 1) (p := fun w : ZMod 8 => w = r ∨ w = q)
        hom hzS (hres ▸ hodd) ht.odd
      omega
  have hfloor {v : ZMod 8} (hv : (4 : ZMod 8) * v = 4) :
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 8) = v → n < 2 * z + 2 * V n := by
    have hc : ∀ q : ZMod 8, (4 : ZMod 8) * q = 4 → (2 : ZMod 8) * q ∈ ({2, 6} : Finset (ZMod 8)) := by
      decide +kernel
    filter_upwards [hP.omits, hn, htails] with n hom hbn ht z hzS hzv
    exact lt_of_complement_tail (k := 2) (p := fun w : ZMod 8 => w ∈ ({2, 6} : Finset (ZMod 8)))
      hom hzS (show (n : ZMod 8) - ((2 : ℕ) : ZMod 8) * (z : ZMod 8) ∈ ({2, 6} : Finset (ZMod 8)) by
        rw [hbn, hzv, Nat.cast_ofNat, ← hv, show (4 : ZMod 8) * v - 2 * v = 2 * v by ring]
        exact hc v hv) ht.even
  have hT : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs₀'))
  obtain ⟨μ₀, h₀⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' (0 : ZMod 8)
  obtain ⟨μr, hMr⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' r
  obtain ⟨μq, hMq⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' q
  obtain ⟨μ₄, hM₄⟩ := Row20.exists_label_mass_at (U := U) (S := S) hs₀' (4 : ZMod 8)
  have hmin : Tendsto (fun n => ((min (V n) ⌊s * n⌋₊ : ℕ) : ℝ) / n) U (𝓝 (min u s)) := by
    refine (hV.min hT).congr' (Eventually.of_forall fun n => ?_)
    change min ((V n : ℝ) / n) ((⌊s * n⌋₊ : ℝ) / n) = ((min (V n) ⌊s * n⌋₊ : ℕ) : ℝ) / n
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
  rw [min_eq_left hus] at hmin
  have hcap₄ := Row20.packedLabelMass_at hs₀' hP.le_atTop hmin hM₄
    (hlate.mono fun n h => ⟨min_le_right _ _, fun z hz => (min_le_left _ _).trans (h z hz)⟩)
  have htotal := Row20.labelMass_sum_at hP h₀ hMr hMq hM₄ hsupport
  have hR := oddMass_le_symmetric hP (by linarith) hus hr hn hV (hfloor hr) hMr
  have hQ := oddMass_le_symmetric hP (by linarith) hus hq hn hV (hfloor hq) hMq
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs₀' 8
  have hz := denseZeroClass_labelMass_le hP (by decide) hs₀' (by linarith) hd hL hno
  have heq : μ 0 = 8 * μ₀ := tendsto_nhds_unique (hL.mass 0) (by
    simpa only [Nat.cast_ofNat, mul_div_assoc] using h₀.const_mul 8)
  have hpos : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  push_cast at hcap₄
  rcases le_max_iff.mp hz with h | h <;> linarith only [h, heq, hpos, hs, hm, hcap₄, hu₀,
    htotal, hR, hQ]

/-- Both kinds of pair have the same allowed labels and the same
three tail alternatives at the weakest admissible rate. -/
private theorem thirteen_eight_support (hP : StandingProfile U S P a)
    (hx₀ : ∀ᶠ n in U, 0 < leastPositive (S n)) (ha : a ≤ 1 / 25)
    (hs : s = 11 / 36) (hu : u ≤ s) (T V : ℕ → ℕ) (R : Finset (ZMod 8))
    (hr₀ : 0 ∈ R) (hcard : R.card = 2 ∨ R.card = 3)
    (hodd : ∀ r ∈ R, r ≠ 0 → (4 : ZMod 8) * r = 4) (hcomp4 : ∀ r ∈ R, 4 - r ∉ R)
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hlabels : ∀ᶠ n in U, 8 ∣ leastPositive (S n) ∧ (n : ZMod 8) = 4 ∧
      (rowResidues (S n) (leastPositive (S n)) (T n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 8) = {0} ∧
      (rowResidues (S n) (leastPositive (S n)) (V n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 8) = R)
    (hbudget : ∀ᶠ n in U, T n ≤ V n ∧ 3 * (T n + V n) + 1 ≤ n + leastPositive (S n))
    (hf : ∀ᶠ n in U, (71 / 200 : ℝ) * leastPositive (S n) <
      ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) +
        (rowResidues (S n) (leastPositive (S n)) (V n)).card) :
    P s < 3 / 55 := by
  by_contra! hm
  have hs₀' : 3 / 10 < s := by linarith
  have hs₁' : s ≤ 43 / 140 := by linarith
  let x (n : ℕ) := leastPositive (S n)
  have hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := hlabels.mono fun _ h => h.2.1
  have hmod : ∀ᶠ n : ℕ in U, (x n : ZMod 8) = 0 :=
    hlabels.mono fun _ h => (ZMod.natCast_eq_zero_iff _ _).mpr h.1
  have hpos := hP.le_atTop (eventually_ge_atTop 100)
  have hxU : ∀ᶠ n : ℕ in U, 500 * x n ≤ 21 * n := by
    filter_upwards [hP.scale.eventually (gt_mem_nhds (ha.trans_lt (by norm_num : (1 / 25 : ℝ) < 21 / 500))),
      hpos] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h' := (div_lt_iff₀ hn₀').mp h
    exact_mod_cast (show (500 : ℝ) * x n ≤ 21 * n by linarith only [h'])
  have hT : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hlarge : ∀ᶠ n : ℕ in U, ⌊s * n⌋₊ + 2 * V n ≤ n := by
    have h := (hT.add (hV.const_mul 2)).eventually
      (gt_mem_nhds (show s + 2 * u < 1 by linarith))
    filter_upwards [h, hpos] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h' : ((⌊s * n⌋₊ + 2 * V n : ℕ) : ℝ) / n < 1 := by
      push_cast
      rwa [add_div, mul_div_assoc]
    exact_mod_cast ((div_lt_one hn₀').mp h').le
  have hgap : ∀ᶠ n : ℕ in U, 2 * ⌊s * n⌋₊ + (T n + V n) ≤ n ∧
      4 * ⌊(1 / 4 : ℝ) * n⌋₊ + 2 * x n + (T n + V n) ≤ n + 2 * ⌊s * n⌋₊ := by
    filter_upwards [hbudget, hxU, hpos] with n hbu hxn hn₀
    have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn₀
    have hTn := Nat.floor_le (mul_nonneg (by linarith : (0 : ℝ) ≤ s) (Nat.cast_nonneg (α := ℝ) n))
    have hTn' := Nat.lt_floor_add_one (s * n)
    have hLn := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (Nat.cast_nonneg (α := ℝ) n))
    have hbu' : (3 : ℝ) * (T n + V n) + 1 ≤ n + x n := by exact_mod_cast hbu.2
    have hxn' : (500 : ℝ) * x n ≤ 21 * n := by exact_mod_cast hxn
    have hsn := mul_le_mul_of_nonneg_right hs₁' (Nat.cast_nonneg (α := ℝ) n)
    have hsn' := mul_le_mul_of_nonneg_right hs₀'.le (Nat.cast_nonneg (α := ℝ) n)
    constructor
    · exact_mod_cast (show (2 : ℝ) * ⌊s * n⌋₊ + (T n + V n) ≤ n by
        linarith only [hTn, hbu', hxn', hsn, hn'])
    · exact_mod_cast (show (4 : ℝ) * ⌊(1 / 4 : ℝ) * n⌋₊ + 2 * x n + (T n + V n) ≤
          n + 2 * ⌊s * n⌋₊ by linarith only [hTn', hLn, hbu', hxn', hsn', hn'])
  have hzero (htail : ∀ᶠ n : ℕ in U, ∀ z : ℕ, T n + V n ≤ z →
      (z : ZMod 8) = 0 → z ∈ S n) : False := by
    have h := profile_le_of_zeroTail hP (by linarith) hx₀ hmod hn hgap htail
    linarith only [h, hs, hm]
  rcases hcard with h2 | h3
  · apply hzero
    filter_upwards [hx₀, hlabels, hbudget, hf] with n hp hQ hbu hex
    exact rated_three_slots_zero_tail (Row2.leastPositive_mem hp) hp hQ.1 hbu.1 hQ.2.2.1
      hQ.2.2.2 h2 hex
  have hErase : (R.erase 0).card = 2 := by rw [Finset.card_erase_of_mem hr₀, h3]
  obtain ⟨r, q, hne, hEq⟩ := Finset.card_eq_two.mp hErase
  have hrr : r ∈ R.erase 0 := by rw [hEq]; simp
  have hqq : q ∈ R.erase 0 := by rw [hEq]; simp
  have hY : R = {0, r, q} := by rw [← Finset.insert_erase hr₀, hEq]
  have hr := hodd r (Finset.mem_erase.mp hrr).2 (Finset.mem_erase.mp hrr).1
  have hq := hodd q (Finset.mem_erase.mp hqq).2 (Finset.mem_erase.mp hqq).1
  have hcomp : r + q ≠ 4 := by
    intro h
    have heq : 4 - r = q := by rw [← h]; ring
    exact hcomp4 r (Finset.mem_erase.mp hrr).2 (heq.symm ▸ (Finset.mem_erase.mp hqq).2)
  have hcases : ∀ᶠ n : ℕ in U,
      (∀ z : ℕ, T n + V n ≤ z → (z : ZMod 8) = 0 → z ∈ S n) ∨
      (∀ z : ℕ, 2 * V n ≤ z → (z : ZMod 8) ∈ ({0, r, q} : Finset (ZMod 8)) + {0, r, q} →
        z ∈ S n) ∨ ThinTailsAt (S n) n (T n) (V n) 400 r q := by
    filter_upwards [hP.omits, hx₀, hxU, hn, hlabels, hbudget, hf] with
      n hom hp hpU hbn hQ hbu hex
    have hpS := Row2.leastPositive_mem hp
    have hXn := hQ.2.2.1
    rcases rated_four_slots_tails hom hpS hp hQ.1 hbn hbu.1 hXn (hQ.2.2.2.trans hY) hne hr hq
      hex with h | h | thin
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (rated_thin_tails thin hpS hp hQ.1 hpU hbu.2 hXn hr hq hne hcomp))
  rcases Ultrafilter.eventually_or.mp hcases with hzero' | hother
  · exact hzero hzero'
  rcases Ultrafilter.eventually_or.mp hother with hdouble | hthin
  · have h := profile_le_of_doubleTails hP (by linarith) hu hr hq hne hcomp hn hV hlarge
      hdouble
    linarith only [h, hs, hm]
  have hu₀ : (1 / 5 : ℝ) ≤ u := by
    apply ge_of_tendsto hV
    filter_upwards [hthin, hbudget, hP.le_atTop (eventually_gt_atTop 0)] with n h hb' hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hle : (n : ℝ) ≤ 5 * V n := by
      exact_mod_cast (show n ≤ 5 * V n by have := h.height; omega)
    exact (le_div_iff₀ hn₀').mpr (by linarith only [hle])
  have hno : (4 : ZMod 8) ∉ R := by
    have h := hcomp4 0 hr₀
    rw [sub_zero] at h
    exact h
  have hlate : ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) ⌊s * n⌋₊ 8 4, V n ≤ z := by
    filter_upwards [hlabels] with n hQ z hz
    by_contra! hbad
    have hzM := Shared.mem_labelMembers.mp hz
    have hzP := natCast_mem_rowResidues (x := x n) hzM.2.1 hbad.le
    have hrow : (z : ZMod 8) ∈ R := by
      rw [← hQ.2.2.2]
      exact Finset.mem_image.mpr ⟨_, hzP, ZMod.cast_natCast hQ.1 z⟩
    exact hno (hzM.2.2 ▸ hrow)
  have htail := thirteen_thin_zero (T := T) hP (hlabels.mono fun _ h => h.1) ha hs hm hu hu₀
    hr hq hne hcomp hn hV (by
      filter_upwards [hgap, hlarge] with n hg hl
      exact ⟨by omega, hl⟩) hthin hlate
  apply hzero
  filter_upwards [htail (1 / 100) (by norm_num), hV.eventually (lt_mem_nhds
    (show 9 / 50 + 1 / 100 < u by linarith)), hP.le_atTop (eventually_gt_atTop 0)]
    with n h hVn hn₀ z hz hz₀
  apply h z hz₀
  have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
  exact ((lt_div_iff₀ hn₀').mp hVn).le.trans (by exact_mod_cast (show V n ≤ z by omega))

theorem thirteen_join_eight_actual (Q : Row20.ActualOrderEightPair U S u)
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hb : a ≤ 1 / 25) (hu : u ≤ 11 / 36) :
    P (11 / 36) < 1 / 18 - 1 / 10000 := by
  refine lt_trans ?_ (by norm_num : (3 : ℝ) / 55 < 1 / 18 - 1 / 10000)
  have h420 := hS.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1
  obtain ⟨ht, hX, hcard, hodd, hcomp⟩ := Q.orderEight_labels h420
  refine thirteen_eight_support hP (hS.mono fun _ h => h.2) hb rfl hu Q.smaller Q.larger
    Q.rightLabels Q.right_zero hcard hodd hcomp Q.larger_limit ?_ Q.budget ?_
  · exact Q.labels.mono fun _ h => ⟨h.1, h.2.1.trans ht, h.2.2.1.trans hX, h.2.2.2⟩
  · exact Q.finite_excess.mono fun _ h =>
      (mul_le_mul_of_nonneg_right (by norm_num : (71 / 200 : ℝ) ≤ 179 / 500)
        (Nat.cast_nonneg _)).trans_lt h

theorem thirteen_join_eight_rated {t rate : ℝ} (Q : RatedTripledPair U S P a t u rate 8)
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hrate : 71 / 200 ≤ rate) (ha : 0 < a) (hb : a ≤ 1 / 25) (hu : u ≤ 11 / 36) :
    P (11 / 36) < 1 / 18 - 1 / 10000 := by
  refine lt_trans ?_ (by norm_num : (3 : ℝ) / 55 < 1 / 18 - 1 / 10000)
  have h420 := hS.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1
  obtain ⟨ht, hX, hcard, hodd, hcomp⟩ := Q.eight_labels hP ha hrate h420
  refine thirteen_eight_support hP (hS.mono fun _ h => h.2) hb rfl hu Q.smaller Q.larger
    Q.rightLabels Q.right_zero hcard hodd hcomp Q.larger_limit ?_ Q.budget ?_
  · exact Q.labels.mono fun _ h => ⟨h.1, h.2.1.trans ht, h.2.2.1.trans hX, h.2.2.2⟩
  · exact Q.finite_excess.mono fun _ h =>
      (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)).trans_lt h

end Erdos361.Reciprocal
