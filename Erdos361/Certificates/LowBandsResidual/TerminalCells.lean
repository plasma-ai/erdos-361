module

public import Erdos361.Certificates.BandsCoupled.ViewSound
import Erdos361.UpperBound.Outer.Bands.Mixed
import Mathlib.Tactic.NormNum

/-! # Terminal mixed-word cells

The earlier row has width at most the right endpoint of the cell. The terminal row has
its own physical width, bounded at the left endpoint. A mixed word cuts the box of the
two row caps by one of three budgets. In each case the largest possible mass fills the
row whose coefficient in the budget is smaller first.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar (real le_real)
open Erdos361.Certificates.BandsCoupled (real_add real_max real_min real_mul real_tsub)

/-- Cap the sum in a two-row box cut by one budget with positive coefficients. -/
def terminalPairCap (C L R r h : NQ) : NQ :=
  if r.le h then
    let x := L.min (C.div r)
    x.add (R.min ((C.tsub (r.mul x)).div h))
  else
    let y := R.min (C.div h)
    (((C.tsub (h.mul y)).div r).min L).add y

/-- The three budgets for one terminal mixed word, including the caps of all other rows. -/
def terminalWordOK (base rest L R hi width : NQ) (r h : ℕ) (large small : NQ) : Bool :=
  let zero := NQ.ofNat 0
  let r₀ := NQ.ofNat r
  let h₀ := NQ.ofNat h
  let a := r₀.div hi
  let b := h₀.div width
  let bounded := (terminalPairCap large L R a b).max
    (terminalPairCap small L R ((NQ.ofNat 2).mul a) b)
  let diverging := terminalPairCap hi L R r₀ h₀
  zero.lt a && zero.lt b && (rest.add (bounded.max diverging)).le base

private theorem real_div (a b : NQ) : real (a.div b) = real a / real b := by
  simp only [real, NQ.val_div, Rat.cast_div]

private theorem real_ofNat (n : ℕ) : real (NQ.ofNat n) = (n : ℝ) := by
  simp only [real, NQ.val_ofNat, Rat.cast_natCast]

private theorem real_pos {q : NQ} (hq : (NQ.ofNat 0).lt q = true) : 0 < real q := by
  have h := (NQ.lt_iff _ _).mp hq
  rw [real, ← Rat.cast_zero]
  exact_mod_cast (show 0 < q.val by simpa [NQ.val_ofNat] using h)

private theorem sum_le_of_ordered_budget {r h C L R X Y : ℝ}
    (hr : 0 < r) (hrh : r ≤ h) (hX : X ≤ L) (hY : Y ≤ R) (hY₀ : 0 ≤ Y)
    (hbudget : r * X + h * Y ≤ C) :
    X + Y ≤ min L (C / r) + min R (max (C - r * min L (C / r)) 0 / h) := by
  refine (Erdos361.mixedRowMass_le_of_budget hr hrh hX hY hY₀ hbudget).trans ?_
  exact add_le_add le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (le_max_left _ _) (hr.trans_le hrh).le))

/-- The cap bounds every feasible pair in the box. -/
theorem terminalPairCap_sound {C L R r h : NQ} {X Y : ℝ}
    (hr : 0 < real r) (hh : 0 < real h) (hX₀ : 0 ≤ X) (hY₀ : 0 ≤ Y)
    (hX : X ≤ real L) (hY : Y ≤ real R) (hbudget : real r * X + real h * Y ≤ real C) :
    X + Y ≤ real (terminalPairCap C L R r h) := by
  unfold terminalPairCap
  split
  · rename_i hrh
    simp only [real_add, real_min, real_div, real_tsub, real_mul]
    exact sum_le_of_ordered_budget hr (le_real hrh) hX hY hY₀ hbudget
  · rename_i hrh
    have hhr : real h ≤ real r := by
      refine le_of_not_ge fun hrh' => hrh ((NQ.le_iff r h).mpr ?_)
      unfold real at hrh'
      exact_mod_cast hrh'
    simp only [real_add, real_min, real_div, real_tsub, real_mul]
    rw [min_comm (max _ _ / _), add_comm X Y, add_comm _ (min (real R) _)]
    exact sum_le_of_ordered_budget hh hhr hY hX hX₀ (by simpa [add_comm] using hbudget)

/-- A passing word closes the cell if its two masses satisfy any of the three budgets. -/
theorem terminalWordOK_sound {base rest L R hi width large small : NQ} {r h : ℕ} {X Y S : ℝ}
    (hok : terminalWordOK base rest L R hi width r h large small = true)
    (hX₀ : 0 ≤ X) (hY₀ : 0 ≤ Y) (hX : X ≤ real L) (hY : Y ≤ real R) (hS : S ≤ real rest)
    (hbudget : (r : ℝ) * X / real hi + h * Y / real width ≤ real large ∨
      2 * r * X / real hi + h * Y / real width ≤ real small ∨
      r * X + h * Y ≤ real hi) :
    S + (X + Y) ≤ real base := by
  simp only [terminalWordOK, Bool.and_eq_true] at hok
  obtain ⟨⟨hr₀, hh₀⟩, hclose⟩ := hok
  have hr := real_pos hr₀
  have hh := real_pos hh₀
  have hr₂ : 0 < real ((NQ.ofNat 2).mul ((NQ.ofNat r).div hi)) := by
    rw [real_mul, real_ofNat]
    exact mul_pos (by simp) hr
  have hr' : 0 < real (NQ.ofNat r) :=
    (div_pos_iff.mp (by rwa [real_div] at hr)).elim And.left
      (fun h => False.elim ((BandsCoupled.real_nonneg _).not_gt h.1))
  have hh' : 0 < real (NQ.ofNat h) :=
    (div_pos_iff.mp (by rwa [real_div] at hh)).elim And.left
      (fun h => False.elim ((BandsCoupled.real_nonneg _).not_gt h.1))
  have hclose' := le_real hclose
  rw [real_add] at hclose'
  refine (add_le_add hS ?_).trans hclose'
  rw [real_max, real_max]
  rcases hbudget with hlarge | hsmall | hdiv
  · have hp := terminalPairCap_sound hr hh hX₀ hY₀ hX hY (by
      simpa only [real_div, real_ofNat, div_mul_eq_mul_div] using hlarge)
    exact hp.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hp := terminalPairCap_sound hr₂ hh hX₀ hY₀ hX hY (by
      simpa only [real_mul, real_div, real_ofNat, Nat.cast_ofNat, div_mul_eq_mul_div,
        mul_div_assoc, mul_assoc] using hsmall)
    exact hp.trans ((le_max_right _ _).trans (le_max_left _ _))
  · have hp := terminalPairCap_sound hr' hh' hX₀ hY₀ hX hY (by
      simpa only [real_ofNat] using hdiv)
    exact hp.trans (le_max_right _ _)

/-- The recorded band-six cell from `15/224` to `33/448` closes for the diverging top.
Its terminal word uses six copies of the earlier row and one of the last row. -/
theorem band6_terminal_two_rows {X Y : ℝ} (hX₀ : 0 ≤ X) (hY₀ : 0 ≤ Y)
    (hX : X ≤ 11 / 896) (hY : Y ≤ 3 / 448)
    (hbudget : 6 * X / (33 / 448) + Y / (3 / 112) ≤ 37 / 32 ∨
      2 * 6 * X / (33 / 448) + Y / (3 / 112) ≤ 13 / 8 ∨
      6 * X + Y ≤ 33 / 448) :
    X + Y ≤ 1 / 56 := by
  have hok : terminalWordOK (NQ.ofFrac 1 56) (NQ.ofNat 0) (NQ.ofFrac 11 896) (NQ.ofFrac 3 448)
      (NQ.ofFrac 33 448) (NQ.ofFrac 3 112) 6 1 (NQ.ofFrac 37 32) (NQ.ofFrac 13 8) = true := by
    decide +kernel
  have h := terminalWordOK_sound (S := 0) hok hX₀ hY₀
    (by simpa [real, NQ.val, NQ.ofFrac, NQ.den] using hX)
    (by simpa [real, NQ.val, NQ.ofFrac, NQ.den] using hY)
    (by simp [real_ofNat]) (by simpa [real, NQ.val, NQ.ofFrac, NQ.den] using hbudget)
  simpa [real, NQ.val, NQ.ofFrac, NQ.den] using h

end Erdos361.Certificates.LowBandsResidual
