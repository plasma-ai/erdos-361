module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.PhaseIntegral
public import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Terminal pair caps -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

/-- Convert quotient fiber capacities to an integer bound with no division. -/
private theorem mul_le_of_slotCapacity {e x N R : ℕ} (hex : e ∣ x) (h : N ≤ R * (x / e)) :
    N * e ≤ R * x := by
  have h' := Nat.mul_le_mul_right e h
  rwa [Nat.mul_assoc, Nat.div_mul_cancel hex] at h'

/-- **Two slots.** The exact quotient cap at an even target is half a period for even order and
`(e + 1) / (2 * e)` periods for odd order. -/
theorem twoSlotQuotientCardCap {S : AddSubmonoid ℕ} {n x U V : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hEven : Even n) (hUV : U ≤ V)
    (hbudget : 2 * (U + V) + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧ ¬ e ∣ n ∧
      let N := (rowResidues S x U).card + (rowResidues S x V).card
      (Even e → 2 * N ≤ x) ∧ (Odd e → (2 * N) * e ≤ (e + 1) * x) := by
  obtain ⟨e, he, hex, hen, -, -, -, hlow, hhigh, -, hU, hV⟩ :=
    halfWordWindowCap hxS hx hn (by decide : 0 < (1 : ℕ)) hUV (by simpa using hbudget)
  let A := (rowResidues S x U).image (ZMod.cast : ZMod x → ZMod e)
  let B := (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod e)
  let N := (rowResidues S x U).card + (rowResidues S x V).card
  let R := A.card + B.card
  have hcap : N ≤ R * (x / e) := by
    dsimp only [R, N]
    rw [Nat.add_mul]
    exact Nat.add_le_add hU hV
  simp only [Fin.sum_univ_one, one_mul] at hlow hhigh
  change 1 + (R - 2) ≤ (A + B).card at hlow
  change 2 * (A + B).card + halfWordFixedPointCorrection e n ≤ e at hhigh
  refine ⟨e, he, hex, hen, ?_, ?_⟩
  · intro hEvenE
    rw [halfWordFixedPointCorrection, ite_eq_right (Nat.not_odd_iff_even.mpr hEvenE),
      ite_eq_left hEven] at hhigh
    have hRank : 2 * R ≤ e := by omega
    calc
      2 * N ≤ 2 * (R * (x / e)) := Nat.mul_le_mul_left 2 hcap
      _ = (2 * R) * (x / e) := by rw [Nat.mul_assoc]
      _ ≤ e * (x / e) := Nat.mul_le_mul_right _ hRank
      _ = x := by rw [Nat.mul_comm, Nat.div_mul_cancel hex]
  · intro hOdd
    rw [halfWordFixedPointCorrection, ite_eq_left hOdd] at hhigh
    have hRank : 2 * R ≤ e + 1 := by omega
    calc
      (2 * N) * e = 2 * (N * e) := Nat.mul_assoc _ _ _
      _ ≤ 2 * (R * x) := Nat.mul_le_mul_left 2 (mul_le_of_slotCapacity hex hcap)
      _ = (2 * R) * x := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ hRank

/-- A cap for all attainable saturated orders is a cap for the whole pair. -/
theorem terminalPairCap_of_saturatedOrders {S : AddSubmonoid ℕ} {n x U V : ℕ} {C : ℝ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hEven : Even n) (hUV : U ≤ V)
    (hbudget : 2 * (U + V) + 1 ≤ n + x) (hC : 1 / 2 ≤ C)
    (horders : ∀ (e : ℕ) (A B : Finset (ZMod e)), SaturatedWindowPair S n x U V e A B →
      ((e : ℝ) + 1) / (2 * e) ≤ C) :
    (((rowResidues S x U).card : ℝ) + (rowResidues S x V).card) / x ≤ C := by
  let N := (rowResidues S x U).card + (rowResidues S x V).card
  rw [← Nat.cast_add]
  change (N : ℝ) / x ≤ C
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  by_cases hN : x < 2 * N
  · obtain ⟨e, A, B, hsat⟩ := halfWordSaturatedWindow hxS hx hn hEven hUV hbudget hN
    have he' : (0 : ℝ) < e := by exact_mod_cast hsat.orderPos
    have hcap : N * (2 * e) ≤ (e + 1) * x := calc
      N * (2 * e) = 2 * (N * e) := by ring
      _ ≤ 2 * ((A.card + B.card) * x) :=
        Nat.mul_le_mul_left 2 (mul_le_of_slotCapacity hsat.orderDvd hsat.capacity)
      _ = (e + 1) * x := by rw [← Nat.mul_assoc, hsat.rank]
    refine le_trans ((div_le_div_iff₀ hx' (by linarith : 0 < 2 * (e : ℝ))).mpr ?_)
      (horders e A B hsat)
    exact_mod_cast hcap
  · have hcap : (2 : ℝ) * N ≤ x := by exact_mod_cast not_lt.mp hN
    exact ((div_le_iff₀ hx').mpr (by linarith : (N : ℝ) ≤ 1 / 2 * x)).trans hC

/-- The first admissible odd order at a multiple of 420 is at least nine. -/
private theorem terminal_order_ge_nine {n e : ℕ} (h420 : 420 ∣ n) (he : 0 < e)
    (hOdd : Odd e) (hen : ¬ e ∣ n) : 9 ≤ e := by
  by_contra! hlt
  have hd : e ∣ 420 := by interval_cases e <;> norm_num [Nat.odd_iff] at *
  exact hen (hd.trans h420)

/-- The odd-order cap decreases with the order. -/
private theorem terminal_orderRatio_le {e E : ℕ} (hE : 0 < E) (hle : E ≤ e) :
    ((e : ℝ) + 1) / (2 * e) ≤ ((E : ℝ) + 1) / (2 * E) := by
  have hE' : (0 : ℝ) < E := by exact_mod_cast hE
  have hle' : (E : ℝ) ≤ e := by exact_mod_cast hle
  have he' := hE'.trans_le hle'
  apply (div_le_div_iff₀ (by linarith : 0 < 2 * (e : ℝ))
    (by linarith : 0 < 2 * (E : ℝ))).mpr
  nlinarith only [hle']

/-- The raw terminal cap at multiples of 420 is `5 / 9`. -/
theorem terminalPairCap_420 {S : AddSubmonoid ℕ} {n x U V : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (h420 : 420 ∣ n) (hUV : U ≤ V)
    (hbudget : 2 * (U + V) ≤ n) :
    (((rowResidues S x U).card : ℝ) + (rowResidues S x V).card) / x ≤ 5 / 9 := by
  have hEven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans h420)
  refine terminalPairCap_of_saturatedOrders hxS hx hn hEven hUV (by omega) (by norm_num) ?_
  intro e A B hsat
  have he := terminal_order_ge_nine h420 hsat.orderPos hsat.orderOdd hsat.targetNotDvd
  exact (terminal_orderRatio_le (by decide : 0 < 9) he).trans (by norm_num)

/-- The terminal cap at multiples of 420 drops to `6 / 11` if order nine cannot saturate. -/
theorem terminalPairCap_420_of_noOrderNine {S : AddSubmonoid ℕ} {n x U V : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (h420 : 420 ∣ n) (hUV : U ≤ V)
    (hbudget : 2 * (U + V) ≤ n)
    (h₉ : ∀ A B : Finset (ZMod 9), ¬ SaturatedWindowPair S n x U V 9 A B) :
    (((rowResidues S x U).card : ℝ) + (rowResidues S x V).card) / x ≤ 6 / 11 := by
  have hEven : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans h420)
  refine terminalPairCap_of_saturatedOrders hxS hx hn hEven hUV (by omega) (by norm_num) ?_
  intro e A B hsat
  have he := terminal_order_ge_nine h420 hsat.orderPos hsat.orderOdd hsat.targetNotDvd
  by_cases he₉ : e = 9
  · subst e
    exact (h₉ A B hsat).elim
  · obtain ⟨k, hk⟩ := hsat.orderOdd
    have he₁ : 11 ≤ e := by omega
    exact (terminal_orderRatio_le (by decide : 0 < 11) he₁).trans (by norm_num)

/-- Excluding a zero tail at height `C` rules out saturation at order nine with any
short cutoff at or below `C * n / 2`, even when the cutoff and supports drift with `n`. -/
theorem eventually_noOrderNine_of_noZeroTail {l : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x : ℕ → ℕ} {C : ℝ} (hxS : ∀ᶠ n in l, x n ∈ S n) (hx : ∀ᶠ n in l, 0 < x n)
    (hNoTail : ¬ LabelTail l S 9 0 C) :
    ∀ᶠ n : ℕ in l, ∀ U V : ℕ, ∀ A B : Finset (ZMod 9), 2 * (U : ℝ) ≤ C * n →
      ¬ SaturatedWindowPair (S n) n (x n) U V 9 A B := by
  by_contra h
  have hbad := Ultrafilter.eventually_not.mpr h
  apply hNoTail
  intro ε hε
  filter_upwards [hbad, hxS, hx] with n hn hxnS hxn
  push Not at hn
  obtain ⟨U, V, A, B, hU, hs⟩ := hn
  intro z hz hzheight
  have hx' : (0 : ℝ) < x n := by exact_mod_cast hxn
  have hεn := mul_nonneg hε.le (Nat.cast_nonneg n)
  have hwidth : U + U < z + x n := by
    exact_mod_cast (show (U : ℝ) + U < z + x n by linarith)
  exact mem_of_halfFull_windowFiber hxnS hxn (by decide) hs.orderDvd (hs.halfFull.1 0 hs.zero)
    (by simpa only [add_zero] using hz) hwidth

/-- **Ultrafilter form.** The terminal cap holds simultaneously at every real cutoff, with the
larger bound confined to the open order-nine interval. -/
theorem eventually_terminalPairCaps_ultrafilter {l : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x : ℕ → ℕ} {C : ℝ} (hxS : ∀ᶠ n in l, x n ∈ S n) (hx : ∀ᶠ n in l, 0 < x n)
    (hn : ∀ᶠ n in l, n ∉ S n) (h420 : ∀ᶠ n : ℕ in l, 420 ∣ n) (hNoTail : ¬ LabelTail l S 9 0 C) :
    ∀ᶠ n : ℕ in l, ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 →
      phaseDensity (S n) n (x n) u + phaseDensity (S n) n (x n) (1 / 2 - u) ≤
        if C / 2 < u ∧ u < 1 / 6 then 5 / 9 else 6 / 11 := by
  have hNoNine := eventually_noOrderNine_of_noZeroTail hxS hx hNoTail
  filter_upwards [hxS, hx, hn, h420, hNoNine] with n hxnS hxn hno hn420 hnoNine
  intro u hu hu₁
  let v := 1 / 2 - u
  let U := ⌊u * n⌋₊
  let V := ⌊v * n⌋₊
  have huv : u ≤ v := by dsimp [v]; linarith
  have hUV : U ≤ V := Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg n))
  have hU : (U : ℝ) ≤ u * n := Nat.floor_le (mul_nonneg hu (Nat.cast_nonneg n))
  have hV : (V : ℝ) ≤ v * n := Nat.floor_le (mul_nonneg (hu.trans huv) (Nat.cast_nonneg n))
  have htotal : 2 * (U + V) ≤ n := by
    have hsum := add_le_add hU hV
    rw [show u * (n : ℝ) + v * n = n / 2 by dsimp [v]; ring] at hsum
    exact_mod_cast (show (2 : ℝ) * ((U : ℝ) + V) ≤ n by linarith)
  rw [phaseDensity, phaseDensity, ← add_div]
  change (((rowResidues (S n) (x n) U).card : ℝ) + (rowResidues (S n) (x n) V).card) / x n ≤ _
  split
  · exact terminalPairCap_420 hxnS hxn hno hn420 hUV htotal
  · rename_i hmid
    apply terminalPairCap_420_of_noOrderNine hxnS hxn hno hn420 hUV htotal
    intro A B hs
    by_cases hshort : u ≤ C / 2
    · apply hnoNine U V A B ?_ hs
      have h' := mul_le_mul_of_nonneg_right (show 2 * u ≤ C by linarith) (Nat.cast_nonneg n)
      linarith
    · have hlong : 1 / 6 ≤ u := by
        by_contra! h
        exact hmid ⟨lt_of_not_ge hshort, h⟩
      have hV' : 3 * V ≤ n := by
        have h' := mul_le_mul_of_nonneg_right (show 3 * v ≤ 1 by dsimp [v]; linarith) (Nat.cast_nonneg n)
        exact_mod_cast (show (3 : ℝ) * V ≤ n by linarith)
      have h₃ : 3 ∣ n := (by decide : 3 ∣ 420).trans hn420
      have hshift := (hs.orderNine hxnS hxn hno h₃ (by omega)).1
      omega

/-- **Uniform eventual form.** A zero-tail exclusion on each finer ultrafilter gives a uniform
cap on the original filter. -/
theorem eventually_terminalPairCaps {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x : ℕ → ℕ} {C : ℝ} (hxS : ∀ᶠ n in l, x n ∈ S n) (hx : ∀ᶠ n in l, 0 < x n)
    (hn : ∀ᶠ n in l, n ∉ S n) (h420 : ∀ᶠ n : ℕ in l, 420 ∣ n)
    (hNoTail : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ l → ¬ LabelTail U S 9 0 C) :
    ∀ᶠ n : ℕ in l, ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 →
      phaseDensity (S n) n (x n) u + phaseDensity (S n) n (x n) (1 / 2 - u) ≤
        if C / 2 < u ∧ u < 1 / 6 then 5 / 9 else 6 / 11 := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro U hU
  exact eventually_terminalPairCaps_ultrafilter (hU hxS) (hU hx) (hU hn) (hU h420) (hNoTail U hU)

end Erdos361
