module

public import Erdos361.Exact.ThirteenJoinData
public import Erdos361.Exact.ThirteenJoinDualCheck
public import Erdos361.UpperBound.Rows.Row26.LeftRectangleLow
import Erdos361.UpperBound.Rows.T5b.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Strict rectangle scores at eleven thirty-sixths

At the last cutoff the two final slabs cover all scales between
133/5720 and 1/25. Each shifted cell admits a strict allocation.
The other cells have dual witnesses below the limiting mass.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row26 Certificates Certificates.MovingCells
open Certificates.Row26Left.RectangleLow
open Certificates.Row26Left.RectangleUpper

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem shifted_lt {B : Geometry} {θ : ℚ} (hθ : 0 < (θ : ℝ))
    (hcap : (θ : ℝ) ≤ 24 / 133) (haL : 133 / 5720 ≤ a) (haR : a ≤ 1 / 25)
    (hal : (B.a0.val : ℝ) ≤ a) (har : a ≤ B.a1.val) (hc : joinShiftOK B θ = true) :
    min ((⌊(11 / 36 : ℝ) / a⌋₊ + 1) * (θ : ℝ) * a)
      (⌊(11 / 36 : ℝ) / a⌋₊ * (θ : ℝ) * a +
        max 0 (11 / 36 - 1 / 6 - (3 * ⌊(11 / 36 : ℝ) / a⌋₊ - 2) * a / 6)) < 1 / 18 := by
  let k : ℕ := ⌊(11 / 36 : ℝ) / a⌋₊
  have ha : 0 < a := by linarith
  have h₀ : (k : ℝ) * a ≤ 11 / 36 :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (by norm_num) ha.le))
  have h₁ : 11 / 36 < ((k : ℝ) + 1) * a :=
    (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one ((11 / 36 : ℝ) / a))
  have hl : 7 ≤ k := Nat.le_floor ((le_div_iff₀ ha).mpr (by norm_num; linarith))
  have hr : k < 14 := by
    by_contra! h
    have h' : (14 : ℝ) ≤ k := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' ha.le]
  have hk : (7 : ℝ) ≤ k := by exact_mod_cast hl
  have ht := of_decide_eq_true (List.all_eq_true.mp hc k (List.mem_range'_1.mpr ⟨hl, by omega⟩))
  rcases ht with h | h | h | h
  · have h' : (11 : ℝ) / 36 < (k : ℝ) * B.a0.val := by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_natCast]
        using (Rat.cast_lt (K := ℝ)).mpr h
    exact (h'.not_ge ((mul_le_mul_of_nonneg_left hal (Nat.cast_nonneg k)).trans h₀)).elim
  · have h' : ((k : ℝ) + 1) * B.a1.val ≤ 11 / 36 := by
      simpa only [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul,
        Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr h
    exact (h₁.not_ge ((mul_le_mul_of_nonneg_left har (by positivity)).trans h')).elim
  · have h' : ((leanCost θ k B.a1.val : ℚ) : ℝ) < 1 / 18 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
    simp only [leanCost, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at h'
    exact (min_le_left _ _).trans_lt ((mul_le_mul_of_nonneg_left har (by positivity)).trans_lt h')
  · have h' : ((trimCost θ k (11 / 36) B.a0.val : ℚ) : ℝ) < 1 / 18 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h
    simp only [trimCost, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_max,
      Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h'
    have hm : (k : ℝ) * (θ : ℝ) - (3 * (k : ℝ) - 2) / 6 ≤ 0 := by
      linarith only [hk, mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α := ℝ) k)]
    apply (min_le_right _ _).trans_lt
    change (k : ℝ) * (θ : ℝ) * a + max 0 (11 / 36 - 1 / 6 - (3 * (k : ℝ) - 2) * a / 6) < 1 / 18
    rw [add_max, add_zero]
    apply max_lt
    · linarith only [mul_le_mul_of_nonneg_left h₀ hθ.le, hcap]
    · rw [add_max] at h'
      linarith only [(max_lt_iff.mp h').2, mul_le_mul_of_nonpos_left hal hm]

private theorem dual_lt (D : ThirteenJoinData U S P a) {c : Cell}
    (hc : cellOK (joinDualCell c) = true)
    (hsl : (c.s0.val : ℝ) ≤ 11 / 36) (hsr : 11 / 36 ≤ (c.s1.val : ℝ))
    (hal : (c.a0.val : ℝ) ≤ a) (har : a ≤ c.a1.val)
    (hrows : 11 / 36 ≤ ((c.bins : ℝ) + 1) * a → ∀ r ∈ c.rows,
      ∑ i ∈ Finset.range c.bins, coeff r i * windowMass P a (11 / 36 - i * a) ≤
        r.cost (position c.s0.val c.s1.val (11 / 36)) (position c.a0.val c.a1.val a)) : False := by
  have hr : 11 / 36 ≤ ((c.bins : ℝ) + 1) * a :=
    hsr.trans ((cellOK_reach hc).trans (mul_le_mul_of_nonneg_left hal (by positivity)))
  have h := T5b.profile_le_of_cell D.hP D.ha hc hsl hsr hal har (hrows hr)
  norm_num [joinDualCell, SQ.val_ofNat, SQ.val_ofNQ, NQ.val_ofFrac] at h
  linarith only [h, D.hm]

open Certificates.Row26Left.RectangleRightLow in
theorem thirteen_join_rectangle_lower (D : ThirteenJoinData U S P a)
    (haL : 133 / 5720 ≤ a) (haR : a ≤ 7 / 250)
    (hshift : P (11 / 36) ≤ min ((⌊(11 / 36 : ℝ) / a⌋₊ + 1) * (24 / 133) * a)
      (⌊(11 / 36 : ℝ) / a⌋₊ * (24 / 133) * a +
        max 0 (11 / 36 - 1 / 6 - (3 * ⌊(11 / 36 : ℝ) / a⌋₊ - 2) * a / 6)))
    (hrows : ∀ {B : Geometry} {kind : Rule} {r : Row},
      (B.s0.val : ℝ) ≤ 11 / 36 → 11 / 36 ≤ (B.s1.val : ℝ) →
      (B.a0.val : ℝ) ≤ a → a ≤ B.a1.val → 11 / 36 ≤ ((B.bins : ℝ) + 1) * a →
      rowOK B (kind, r) = true →
      ∑ i ∈ Finset.range B.bins, coeff r i * windowMass P a (11 / 36 - i * a) ≤
        rectangleCost B r (11 / 36) a) : False := by
  have h := slabs_ok slab7 (List.getElem_mem (l := slabs) (by decide : 7 < slabs.length))
  obtain ⟨hchecks, hcover⟩ := Bool.and_eq_true_iff.mp h
  have hslab : (slab7.lo.val : ℝ) ≤ 11 / 36 := by
    change ((NQ.ofFrac 2023 6624).val : ℝ) ≤ _
    norm_num [NQ.val_ofFrac]
  have hend : (11 : ℝ) / 36 ≤ slab7.hi.val := by
    change _ ≤ ((NQ.ofFrac 11 36).val : ℝ)
    norm_num [NQ.val_ofFrac]
  have haL' : ((NQ.ofFrac 133 5720).val : ℝ) ≤ a := by simpa [NQ.val_ofFrac] using haL
  have haR' : a ≤ ((NQ.ofFrac 7 250).val : ℝ) := by simpa [NQ.val_ofFrac] using haR
  obtain ⟨c, hcmem, hsl, hsr, hal, har⟩ := scaleCover_sound hslab hend haR'
    (slab7.cells.map Witness.cell) (NQ.ofFrac 133 5720) haL' (by norm_num [NQ.val_ofFrac]) hcover
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hcmem
  have hw := List.all_eq_true.mp hchecks W hW
  have hc := List.all_eq_true.mp joinLowerOK_checked W hW
  change (W.box.s0.val : ℝ) ≤ 11 / 36 at hsl
  change (11 : ℝ) / 36 ≤ W.box.s1.val at hsr
  change (W.box.a0.val : ℝ) ≤ a at hal
  change a ≤ W.box.a1.val at har
  cases hp : W.plan with
  | shifted =>
    simp only [joinLowerOK, hp] at hc
    have hlt := shifted_lt (by norm_num) (by norm_num) haL (haR.trans (by norm_num)) hal har hc
    rw [D.hm] at hshift
    simp only [Rat.cast_div, Rat.cast_ofNat] at hlt
    exact hlt.not_ge hshift
  | dual rows =>
    simp only [joinLowerOK, hp] at hc
    simp only [Witness.ok, hp, Bool.and_eq_true] at hw
    refine dual_lt D hc hsl hsr hal har ?_
    intro hreach r hr
    obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr
    exact hrows hsl hsr hal har hreach (List.all_eq_true.mp hw.1 rw hrw)

open Certificates.Row26Right.RectangleUpper in
theorem thirteen_join_rectangle_upper (D : ThirteenJoinData U S P a)
    (haL : 7 / 250 ≤ a) (haR : a ≤ 1 / 25)
    (hshift : P (11 / 36) ≤ min ((⌊(11 / 36 : ℝ) / a⌋₊ + 1) * (359 / 2000) * a)
      (⌊(11 / 36 : ℝ) / a⌋₊ * (359 / 2000) * a +
        max 0 (11 / 36 - 1 / 6 - (3 * ⌊(11 / 36 : ℝ) / a⌋₊ - 2) * a / 6)))
    (hrows : ∀ {B : Geometry} {kind : UpperRule} {r : Row},
      (B.s0.val : ℝ) ≤ 11 / 36 → 11 / 36 ≤ (B.s1.val : ℝ) →
      (B.a0.val : ℝ) ≤ a → a ≤ B.a1.val → 11 / 36 ≤ ((B.bins : ℝ) + 1) * a →
      rightRowOK B (kind, r) = true →
      ∑ i ∈ Finset.range B.bins, coeff r i * windowMass P a (11 / 36 - i * a) ≤
        rectangleCost B r (11 / 36) a) : False := by
  have h := rightSlabs_ok slab9 (List.getElem_mem (l := rightSlabs) (by decide : 9 < rightSlabs.length))
  obtain ⟨hchecks, hcover⟩ := Bool.and_eq_true_iff.mp h
  have hslab : (slab9.lo.val : ℝ) ≤ 11 / 36 := by
    change ((NQ.ofFrac 2023 6624).val : ℝ) ≤ _
    norm_num [NQ.val_ofFrac]
  have hend : (11 : ℝ) / 36 ≤ slab9.hi.val := by
    change _ ≤ ((NQ.ofFrac 11 36).val : ℝ)
    norm_num [NQ.val_ofFrac]
  have haL' : ((NQ.ofFrac 7 250).val : ℝ) ≤ a := by simpa [NQ.val_ofFrac] using haL
  have haR' : a ≤ ((NQ.ofFrac 1 25).val : ℝ) := by simpa [NQ.val_ofFrac] using haR
  obtain ⟨c, hcmem, hsl, hsr, hal, har⟩ := scaleCover_sound hslab hend haR'
    (slab9.cells.map UpperWitness.cell) (NQ.ofFrac 7 250) haL' (by norm_num [NQ.val_ofFrac]) hcover
  obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hcmem
  have hw := List.all_eq_true.mp hchecks W hW
  have hc := List.all_eq_true.mp joinUpperOK_checked W hW
  change (W.box.s0.val : ℝ) ≤ 11 / 36 at hsl
  change (11 : ℝ) / 36 ≤ W.box.s1.val at hsr
  change (W.box.a0.val : ℝ) ≤ a at hal
  change a ≤ W.box.a1.val at har
  cases hp : W.plan with
  | shifted =>
    simp only [joinUpperOK, hp] at hc
    have hlt := shifted_lt (by norm_num) (by norm_num) (by linarith only [haL]) haR hal har hc
    rw [D.hm] at hshift
    simp only [Rat.cast_div, Rat.cast_ofNat] at hlt
    exact hlt.not_ge hshift
  | dual rows =>
    simp only [joinUpperOK, hp] at hc
    simp only [rightWitnessOK, hp, Bool.and_eq_true] at hw
    refine dual_lt D hc hsl hsr hal har ?_
    intro hreach r hr
    obtain ⟨rw, hrw, rfl⟩ := List.mem_map.mp hr
    exact hrows hsl hsr hal har hreach (List.all_eq_true.mp hw.1 rw hrw)

end Erdos361.Reciprocal
