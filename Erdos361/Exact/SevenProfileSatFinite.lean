module

public import Erdos361.UpperBound.Rows.Row16.G15ShiftedLabels
public import Erdos361.Certificates.Row16G15Shifted.Sound
public import Erdos361.UpperBound.Rows.Row16.FloorTrimGeometry
import Erdos361.Certificates.Row16FloorRank.Sound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict row 16 bounds at the finite saturated orders -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Reciprocal

open Row16

open Certificates.Row16R40Envelope (occupancy point point_budget point_last word)
open Certificates.Row16G15Shifted (Cell)

/-- Keep the strict inequality of the checked cell score when summing the
width bounds for a saturated quotient. -/
private theorem seven_frozen_cell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s ell : ℝ} {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)} {C : Cell}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (he : 0 < e)
    (hs : 0 ≤ s) (hH : 0 ≤ 1 - ell) (hD : a < 2 * ell - 1)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hcard : 2 * T.card + 1 = e)
    (hmiss : b ∉ T + T) (htail : ∀ c ∈ T, LabelTail U S e c (1 - ell))
    (hCs₀ : (C.lower.val : ℝ) ≤ s) (hCs₁ : s ≤ C.upper.val) (hCa₀ : (C.small.val : ℝ) ≤ a)
    (hB : (C.budget.val : ℝ) ≤ ell) (hgate : C.gate = true)
    (hscore : (C.score e).val < (e : ℝ) * ((2 * C.lower.val - 1 / 6) / 7)) :
    P s < (2 * s - 1 / 6) / 7 := by
  classical
  obtain ⟨V, z, hz, hmass, hearly, hcap⟩ := g15_shifted_label_widths hP h60 he
    hs hH hD hb hT₀ hcard hmiss htail
  obtain ⟨hsmall, _, hEarly, hDE₀, hDE₁, hBu, _⟩ := Cell.bounds hgate
  let m := (e + 1) / 2
  have hm : 0 < m := by dsimp [m]; omega
  let A : ℝ := C.small.val
  let D : ℝ := C.split.val
  let cut (i : ℕ) : ℝ := (C.cut m i).val
  let w (r : ZMod e) := z r - A
  have hA₀ : 0 ≤ A := by dsimp [A]; exact_mod_cast Certificates.NQ.val_nonneg C.small
  have hz₀ (r : ZMod e) (hr : r ∈ V) : 0 ≤ w r := sub_nonneg.mpr (hCa₀.trans (hz r hr))
  have hcut₀ : cut 0 = 0 := by
    rw [show cut 0 = (C.cut m 0).val from rfl, Cell.cast_cut, Certificates.Row16R40Envelope.cast_point]
    change max 0 (0 - A) = 0
    exact max_eq_left (by linarith only [hA₀])
  have hcut₁ : cut m = (C.upper.val : ℝ) - A := by
    rw [show cut m = (C.cut m m).val from rfl, Cell.cast_cut, point_last hm hBu,
      max_eq_right (sub_nonneg.mpr hsmall)]
  have hsplit : D = (C.early.val : ℝ) - A := Cell.cast_split hDE₀
  have hsplit₀ : 0 ≤ D := by rw [hsplit]; exact sub_nonneg.mpr hDE₀
  have hsplit₁ : D ≤ cut m := by rw [hsplit, hcut₁]; exact sub_le_sub_right hDE₁ _
  have hEarly' : (V.filter fun r => w r < D).card ≤ 2 := by
    apply le_trans (Finset.card_le_card ?_) hearly
    intro r hr
    obtain ⟨hV, hlt⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hV, ?_⟩
    change z r - A < D at hlt
    rw [hsplit, hEarly] at hlt
    linarith only [hlt, hB]
  have hcap' (j : ℕ) (_hj : j < m) :
      (V.filter fun r => w r < cut (j + 1)).card ≤ occupancy e 60 m (word m j) := by
    let p : ℝ := (point C.upper C.budget m (j + 1)).val
    have hcut : cut (j + 1) = max 0 (p - A) := Cell.cast_cut C m (j + 1)
    by_cases hp : p ≤ A
    · have hEmpty : (V.filter fun r => w r < cut (j + 1)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        obtain ⟨hV, hh⟩ := Finset.mem_filter.mp hr
        rw [hcut, max_eq_left (sub_nonpos.mpr hp)] at hh
        exact (not_lt_of_ge (hz₀ r hV)) hh
      rw [hEmpty, Finset.card_empty]
      exact Nat.zero_le _
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hp))] at hcut
      have hw : 0 < word m j := by unfold word; positivity
      have hb' : (word m j : ℝ) * p ≤ ell := (point_budget C.upper C.budget m j).trans hB
      apply le_trans (Finset.card_le_card ?_) (hcap (word m j) p hw hb')
      intro r hr
      obtain ⟨hV, hh⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_filter.mpr ⟨hV, ?_⟩
      change z r - A < cut (j + 1) at hh
      rw [hcut] at hh
      linarith only [hh]
  have hrect := width_le_splitRectangles V w cut m hsplit₀ hsplit₁ (C.cut_mono m) hcut₀ hz₀
    (fun j => occupancy e 60 m (word m j)) 2 hcap' hEarly'
  have hmass' : (e : ℝ) * P s ≤ ∑ r ∈ V, max 0 (cut m - w r) := by
    apply hmass.trans
    apply Finset.sum_le_sum
    intro r _
    rw [hcut₁, show (C.upper.val : ℝ) - A - w r = C.upper.val - z r by dsimp [w]; ring]
    exact max_le_max_left 0 (sub_le_sub_right hCs₁ _)
  have h := hmass'.trans hrect
  change (e : ℝ) * P s ≤
    (∑ i ∈ Finset.range m, (min (occupancy e 60 m (word m i)) 2 : ℕ) *
      (min D (cut (i + 1)) - min D (cut i))) +
    ∑ i ∈ Finset.range m, (occupancy e 60 m (word m i) : ℝ) *
      (max 0 (cut (i + 1) - D) - max 0 (cut i - D)) at h
  have hscore' := (h.trans_eq (C.cast_score e).symm).trans_lt hscore
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hle := lt_of_mul_lt_mul_left hscore' heR.le
  linarith only [hle, hCs₀]

open Certificates.Row16FloorRank (aKnot budget_val cell cell_checks cells_cover loss loss_val orders sKnot)

private theorem seven_cell_loss {i j : ℕ} {s a : ℝ}
    (hs : s ≤ (sKnot (i + 1)).val) (ha₀ : (aKnot j).val ≤ a) (ha₁ : a ≤ (aKnot (j + 1)).val) :
    floorTrimLoss s a ≤ (loss i j).val := by
  rw [loss_val]
  have haN : (0 : ℝ) ≤ (aKnot (j + 1)).val := by exact_mod_cast Certificates.NQ.val_nonneg _
  apply le_min
  · apply max_le (by linarith only [haN])
    exact (min_le_left _ _).trans (by linarith only [ha₁])
  · apply max_le (le_max_right _ _)
    refine (min_le_right _ _).trans (le_max_of_le_left ?_)
    linarith only [hs, ha₀, le_max_left (4 * ((sKnot (i + 1)).val : ℝ) - 1) 0]

/-- The checked floor rank integrals cover all odd finite orders from eleven
through forty-one that do not divide sixty. -/
theorem seven_saturated_finite {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (he₀ : 11 ≤ e) (he₁ : e < 43) (heodd : Odd e) (heno : ¬ e ∣ 60)
    (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825) (ha₁ : a ≤ 17 / 200)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC₀ : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s + floorTrimLoss s a)) :
    P s < (2 * s - 1 / 6) / 7 := by
  let δ := floorTrimLoss s a
  let ell := 2 * s - δ
  have hs : 0 ≤ s := by linarith only [hs₀]
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  have hδ₀ : 0 ≤ δ := le_max_left _ _
  have hδ₁ : δ ≤ a / 2 := max_le (by linarith only [ha]) (min_le_left _ _)
  have hH : 0 ≤ 1 - ell := by dsimp only [ell]; linarith only [hs₁, hδ₀]
  have hD : a < 2 * ell - 1 := by dsimp only [ell]; linarith only [hs₀, ha₁, hδ₁]
  have hord : e ∈ orders := by
    obtain ⟨k, rfl⟩ := heodd
    have hk₀ : 5 ≤ k := by omega
    have hk₁ : k ≤ 20 := by omega
    interval_cases k <;> first | exact (heno (by decide)).elim | simp [orders]
  obtain ⟨i, hi, j, hj, hsl, hsu, hal, hau⟩ := cells_cover hs₀ hs₁ ha ha₁
  obtain ⟨hgate, hscore⟩ := cell_checks hi hj hord
  have hB : (((cell i j).budget.val : ℝ)) ≤ ell := by
    rw [budget_val hgate]
    have h := seven_cell_loss hsu hal hau
    dsimp only [ell, δ]
    linarith only [hsl, h]
  have hTail : ∀ c ∈ C, LabelTail U S e c (1 - ell) := by
    simpa only [show 1 - ell = 1 - 2 * s + δ by dsimp only [ell]; ring] using htail
  exact seven_frozen_cell hP h60 (by omega) hs hH hD hb hC₀ hcard hmiss hTail
    hsl hsu hal hB hgate hscore

end Erdos361.Reciprocal
