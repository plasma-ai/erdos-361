module

public import Erdos361.Certificates.Row25Missing13.CensusMatching
import Erdos361.Certificates.Kernel
import Erdos361.UpperBound.Rows.Row0.HallWidth
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict rectangle costs for order thirteen

Only five triples of order, rank and rectangle size can give equality.
For a nonempty rectangle, both sides enlarged by the stabilizer have
sizes divisible by its order. Kneser's bound leaves no such multiple
in any of the five cases.
-/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (addStab subFin)

namespace Erdos361.Reciprocal

open Certificates Row25Missing13 Row25Missing13.CensusKernel

/-- A strict inequality at both endpoints holds throughout the interval. -/
theorem fourth_affine_pos {p q s : ℝ} (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200)
    (h₀ : 0 < p + q * (41 / 180)) (h₁ : 0 < p + q * (47 / 200)) : 0 < p + q * s := by
  rcases le_total 0 q with hq | hq
  · linarith [mul_le_mul_of_nonneg_left hlo hq]
  · linarith [mul_le_mul_of_nonpos_left hhi hq]

private theorem fourth_rect_cases {e r c : ℕ} (he₀ : 0 < e) (he : e ≤ 63)
    (hr : 4 * r ≤ e + 1) (hc : c ≤ 2 * r)
    (hl : c * 32 + 9 * r ≤ 12 * e) (hu : c * 37 + 10 * r ≤ 14 * e)
    (heq : c * 32 + 9 * r = 12 * e ∨ c * 37 + 10 * r = 14 * e) :
    (e = 19 ∧ r = 4 ∧ c = 6) ∨ (e = 38 ∧ r = 8 ∧ c = 12) ∨
    (e = 46 ∧ r = 8 ∧ c = 15) ∨ (e = 49 ∧ r = 12 ∧ c = 15) ∨
    (e = 57 ∧ r = 12 ∧ c = 18) := by
  -- Only the lower endpoint can be tight. Then the rank is a
  -- multiple of four and the rectangle size a multiple of three.
  have ht : c * 32 + 9 * r = 12 * e := by omega
  have hr₄ : 4 ∣ r := (by decide : Nat.Coprime 4 9).dvd_of_dvd_mul_left
    ⟨3 * e - 8 * c, by omega⟩
  have hc₃ : 3 ∣ c := (by decide : Nat.Coprime 3 32).dvd_of_dvd_mul_left
    ⟨4 * e - 3 * r, by omega⟩
  obtain ⟨i, rfl⟩ := hr₄
  obtain ⟨j, rfl⟩ := hc₃
  have heq' : e = 8 * j + 3 * i := by omega
  have hi : 1 ≤ i := by omega
  have hi' : i ≤ 3 := by omega
  interval_cases i <;> omega

private theorem fourth_rect_divisor {e r c h m : ℕ} (he₀ : 0 < e) (he : e ≤ 63)
    (hr : 4 * r ≤ e + 1) (hc : c ≤ 2 * r)
    (hl : c * 32 + 9 * r ≤ 12 * e) (hu : c * 37 + 10 * r ≤ 14 * e)
    (heq : c * 32 + 9 * r = 12 * e ∨ c * 37 + 10 * r = 14 * e)
    (hd : h ∣ e) (hdm : h ∣ m) (hlo : c ≤ m) (hh : 2 * h ≤ m) (hhi : m ≤ r + h) :
    False := by
  rcases fourth_rect_cases he₀ he hr hc hl hu heq with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact (show ∀ t ≤ 4, 2 ≤ t → ¬ t ∣ 19 by decide) h (by omega) (by omega) hd
  · exact (show ∀ t ≤ 8, 4 ≤ t → ¬ t ∣ 38 by decide) h (by omega) (by omega) hd
  · exact (show ∀ t ≤ 8, 7 ≤ t → ¬ t ∣ 46 by decide) h (by omega) (by omega) hd
  · have h7 := (show ∀ t ≤ 12, 3 ≤ t → t ∣ 49 → t = 7 by decide) h (by omega) (by omega) hd
    subst h
    omega
  · exact (show ∀ t ≤ 12, 6 ≤ t → ¬ t ∣ 57 by decide) h (by omega) (by omega) hd

/-- Every admissible rectangle has a strict cost at both endpoints. -/
private theorem fourth_rect_cost {e : ℕ} [NeZero e] {A X Y : Finset (ZMod e)}
    (he : e ≤ 63) (hr : 4 * A.card ≤ e + 1)
    (hX : X ⊆ A) (hY : Y ⊆ A) (hXY : X + Y ⊆ A)
    (hl : (X.card + Y.card) * 32 + 9 * A.card ≤ 12 * e)
    (hu : (X.card + Y.card) * 37 + 10 * A.card ≤ 14 * e) :
    (X.card + Y.card) * 32 + 9 * A.card < 12 * e ∧
    (X.card + Y.card) * 37 + 10 * A.card < 14 * e := by
  classical
  have he₀ := Nat.pos_of_neZero e
  have hx := Finset.card_le_card hX
  have hy := Finset.card_le_card hY
  have hxy := Finset.card_le_card hXY
  have hc : X.card + Y.card ≤ 2 * A.card := by omega
  by_contra! h
  have heq : (X.card + Y.card) * 32 + 9 * A.card = 12 * e ∨
      (X.card + Y.card) * 37 + 10 * A.card = 14 * e := by omega
  have hc' : A.card < X.card + Y.card := by
    rcases fourth_rect_cases he₀ he hr hc hl hu heq with h | h | h | h | h <;> omega
  have hx₀ : 0 < X.card := by omega
  have hy₀ : 0 < Y.card := by omega
  let H := addStab (X + Y)
  have hH : (subFin H).card = Nat.card H := by
    simp only [subFin, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hd : (subFin H).card ∣ e := by
    refine ⟨H.index, ?_⟩
    rw [hH, AddSubgroup.card_mul_index, Nat.card_zmod]
  have hle (B : Finset (ZMod e)) : B.card ≤ (B + subFin H).card :=
    Finset.card_le_card fun b hb =>
      Finset.mem_add.mpr ⟨b, hb, 0, OpenMathAgents.zero_mem_subFin H, add_zero b⟩
  have hdiv (B : Finset (ZMod e)) : (subFin H).card ∣ (B + subFin H).card := by
    rw [OpenMathAgents.card_add_subFin]
    exact dvd_mul_left _ _
  have hkn := Shared.kneser X Y (Finset.card_pos.mp hx₀) (Finset.card_pos.mp hy₀)
  have hx' := Nat.le_of_dvd (hx₀.trans_le (hle X)) (hdiv X)
  have hy' := Nat.le_of_dvd (hy₀.trans_le (hle Y)) (hdiv Y)
  exact fourth_rect_divisor he₀ he hr hc hl hu heq hd (dvd_add (hdiv X) (hdiv Y))
    (Nat.add_le_add (hle X) (hle Y)) (by omega) (hkn.trans (Nat.add_le_add_right hxy _))

/-- Apply the Hall width estimate with integer caps rounded strictly
below the two endpoint bounds. -/
theorem fourth_rect_strict {e : ℕ} [NeZero e] {A : Finset (ZMod e)} {b : ZMod e}
    {R : ℕ} {s a : ℝ} {w : ZMod e → ℝ} (he : e ≤ 63) (hrank : 4 * A.card ≤ e + 1)
    (hlo : 41 / 180 ≤ s) (hhi : s ≤ 47 / 200) (hw : WidthsHold s A b a w)
    (ha : minimum ≤ a) (hr : A.card ≤ R) (hRe : R ≤ e)
    (hcap : ∀ X Y : Finset (ZMod e), X ⊆ A → Y ⊆ A → X + Y ⊆ A →
      X.card + Y.card ≤ rectCap e R) :
    ∑ x ∈ A, w x < e * bound s := by
  let C := min ((12 * e - 9 * A.card - 1) / 32) ((14 * e - 10 * A.card - 1) / 37)
  have hstrict (X Y : Finset (ZMod e)) (hX : X ⊆ A) (hY : Y ⊆ A) (hXY : X + Y ⊆ A) :
      X.card + Y.card ≤ C := by
    have h := hcap X Y hX hY hXY
    simp only [rectCap, nat_div, Nat.sub_eq, Nat.mul_eq, le_min_iff] at h
    obtain ⟨hl, hu⟩ := fourth_rect_cost he hrank hX hY hXY (by omega) (by omega)
    exact le_min (by omega) (by omega)
  have hrC : A.card ≤ C := by
    simpa using hstrict A ∅ Finset.Subset.rfl (Finset.empty_subset _) (by simp)
  have hsite : ∀ x ∈ A, w x ≤ s - minimum := fun x hx => (hw.site x hx).trans (by linarith)
  have hedge (x : ZMod e) (hx : x ∈ A) (y : ZMod e) (hy : y ∈ A) (hn : x + y ∉ A) :
      w x + w y ≤ s := by
    simpa [hw.offSupport _ hn] using hw.translation x hx y hy
  have hmatch := Erdos361.Row0.hall_width (C := A) (d := C - A.card) (a := minimum) (s := s)
    (by norm_num [minimum]; linarith)
    (by intro X Y hX hY hXY; rw [Nat.add_sub_of_le hrC]; exact hstrict X Y hX hY hXY)
    hsite hedge
  have he₀ := Nat.pos_of_neZero e
  have hl : C * 32 + 9 * A.card < 12 * e := by
    have : C ≤ (12 * e - 9 * A.card - 1) / 32 := min_le_left _ _
    omega
  have hu : C * 37 + 10 * A.card < 14 * e := by
    have : C ≤ (14 * e - 10 * A.card - 1) / 37 := min_le_right _ _
    omega
  have hl' : (C : ℝ) * 32 + 9 * A.card < 12 * (e : ℝ) := by exact_mod_cast hl
  have hu' : (C : ℝ) * 37 + 10 * A.card < 14 * (e : ℝ) := by exact_mod_cast hu
  have hend := fourth_affine_pos (p := (C : ℝ) / 20 - A.card / 20 - e / 26)
    (q := 6 * e / 13 - C) hlo hhi (by linarith) (by linarith)
  norm_num [minimum, Nat.cast_sub hrC] at hmatch
  unfold bound
  linarith

end Erdos361.Reciprocal
