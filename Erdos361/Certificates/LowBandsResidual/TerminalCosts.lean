module

public import Erdos361.Certificates.BandsScalar.Rank
import Erdos361.Certificates.BandsCoupled.ViewSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Rank costs for terminal mixed words

The two multiplicities share a greatest common divisor. The weighted sum of
the two ranks minus their base terms lies on its grid. The scan bounds the
resulting rank costs at the missing orders and uses the Kneser tail above
the scan.
-/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar (real le_real scan scan_sound)
open Erdos361.Certificates.BandsCoupled (real_add real_eq)

/-- The two reflection fixed points when both multiplicities and the order are even. -/
def terminalEvenSaving (r h d : ℕ) : ℕ :=
  cond (Nat.beq (r % 2) 0 && Nat.beq (h % 2) 0 && Nat.beq (d % 2) 0) 2 0

/-- The even saving in propositional form. -/
theorem terminalEvenSaving_eq (r h d : ℕ) :
    terminalEvenSaving r h d = if r % 2 = 0 ∧ h % 2 = 0 ∧ d % 2 = 0 then 2 else 0 := by
  unfold terminalEvenSaving
  by_cases hr : r % 2 = 0 <;> by_cases hh : h % 2 = 0 <;> by_cases hd : d % 2 = 0 <;>
    simp [hr, hh, hd]

/-- The two-rank numerator after rounding the rank allowance down to its grid. -/
def terminalRankNumerator (r h d : ℕ) : ℕ :=
  let g := Nat.gcd r h
  Nat.add (Nat.add r h) (Nat.mul g (Nat.div (Nat.sub (Nat.sub d 2)
    (terminalEvenSaving r h d)) g))

/-- The upper bound for one order, ignoring orders dividing the modulus. -/
def terminalCostTest (m r h : ℕ) (C : NQ) (d : ℕ) : Bool :=
  Nat.beq (m % d) 0 || (NQ.ofFrac (terminalRankNumerator r h d) d).le C

/-- The small and large budgets, using the reciprocal tail from `stop`. -/
def terminalCostsOK (m J stop r h : ℕ) (large small : NQ) : Bool :=
  scan 2 J (terminalCostTest m r h small) &&
    scan J stop (terminalCostTest m r h large) &&
    ((NQ.ofNat 1).add (NQ.ofFrac (Nat.sub (Nat.add r h) 2) stop)).le large

private theorem weightedRank_le_numerator {r h d j j' : ℕ} (hr : 0 < r)
    (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hrank : r * (j - 1) + h * (j' - 1) + 2 + terminalEvenSaving r h d ≤ d) :
    r * j + h * j' ≤ terminalRankNumerator r h d := by
  let g := r.gcd h
  let W := r * (j - 1) + h * (j' - 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hr
  have hgW : g ∣ W :=
    Nat.dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left r h) _)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right r h) _)
  obtain ⟨q, hq⟩ := hgW
  have hcap : W ≤ d - 2 - terminalEvenSaving r h d := by omega
  have hq' : q ≤ (d - 2 - terminalEvenSaving r h d) / g := by
    apply (Nat.le_div_iff_mul_le hg).mpr
    rwa [Nat.mul_comm, ← hq]
  have hleft : r * (j - 1) + r = r * j := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  have hright : h * (j' - 1) + h = h * j' := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj']
  have hmul := Nat.mul_le_mul_left g hq'
  rw [← hq] at hmul
  change r * j + h * j' ≤ r + h + g * ((d - 2 - terminalEvenSaving r h d) / g)
  omega

private theorem terminalCostTest_sound {m r h d j j' : ℕ} {C : NQ}
    (hok : terminalCostTest m r h C d = true) (hd : 0 < d) (hm : ¬ d ∣ m) (hr : 0 < r)
    (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hrank : r * (j - 1) + h * (j' - 1) + 2 + terminalEvenSaving r h d ≤ d) :
    ((r : ℝ) * j + h * j') / d ≤ real C := by
  simp only [terminalCostTest, Bool.or_eq_true, Nat.beq_eq] at hok
  rcases hok with he | he
  · exact False.elim (hm (Nat.dvd_of_mod_eq_zero he))
  have hC := le_real he
  rw [real_eq] at hC
  have hden : (NQ.ofFrac (terminalRankNumerator r h d) d).den = d :=
    NQ.succ_sub_one hd
  change (terminalRankNumerator r h d : ℝ) /
    ((NQ.ofFrac (terminalRankNumerator r h d) d).den : ℝ) ≤ real C at hC
  rw [hden] at hC
  exact (div_le_div_of_nonneg_right
    (by exact_mod_cast weightedRank_le_numerator hr hj hj' hrank) (by positivity)).trans hC

/-- A checked pair of costs bounds the weighted ranks at every allowed order. -/
theorem terminalCostsOK_sound {m J stop r h d j j' : ℕ} {large small : NQ}
    (hok : terminalCostsOK m J stop r h large small = true)
    (hstop : 0 < stop) (hr : 0 < r) (hh : 0 < h) (hd : 2 ≤ d) (hm : ¬ d ∣ m)
    (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hrank : r * (j - 1) + h * (j' - 1) + 2 + terminalEvenSaving r h d ≤ d) :
    (d < J → ((r : ℝ) * j + h * j') / d ≤ real small) ∧
      (J ≤ d → ((r : ℝ) * j + h * j') / d ≤ real large) := by
  simp only [terminalCostsOK, Bool.and_eq_true] at hok
  obtain ⟨⟨hsmall, hlarge⟩, htail⟩ := hok
  refine ⟨fun hdJ => terminalCostTest_sound (scan_sound hsmall hd hdJ) (by omega) hm hr hj hj'
    hrank, fun hdJ => ?_⟩
  rcases lt_or_ge d stop with hlt | hge
  · exact terminalCostTest_sound (scan_sound hlarge hdJ hlt) (by omega) hm hr hj hj' hrank
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs₀ : (0 : ℝ) < stop := by exact_mod_cast hstop
  have hge' : (stop : ℝ) ≤ d := by exact_mod_cast hge
  have hgap : ((r : ℝ) + h - 2) = (↑(r + h - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ r + h)]
    push_cast
    rfl
  have hbudget : (r : ℝ) * j + h * j' ≤ d + ((r : ℝ) + h - 2) := by
    have hb : ((↑(r * (j - 1) + h * (j' - 1) + 2 : ℕ) : ℝ)) ≤ d := by
      exact_mod_cast (show r * (j - 1) + h * (j' - 1) + 2 ≤ d by omega)
    push_cast [Nat.cast_sub hj, Nat.cast_sub hj'] at hb
    linarith
  have hc := le_real htail
  have hone : real (NQ.ofNat 1) = 1 := by simp [real, NQ.val_ofNat]
  rw [real_add, hone, real_eq (NQ.ofFrac _ _)] at hc
  have hden : (NQ.ofFrac (Nat.sub (Nat.add r h) 2) stop).den = stop := NQ.succ_sub_one hstop
  change 1 + (↑(r + h - 2 : ℕ) : ℝ) /
    ((NQ.ofFrac (Nat.sub (Nat.add r h) 2) stop).den : ℝ) ≤ real large at hc
  rw [hden, ← hgap] at hc
  calc
    ((r : ℝ) * j + h * j') / d ≤ (d + ((r : ℝ) + h - 2)) / d :=
      div_le_div_of_nonneg_right hbudget hd₀.le
    _ = 1 + ((r : ℝ) + h - 2) / d := by rw [add_div, div_self hd₀.ne']
    _ ≤ 1 + ((r : ℝ) + h - 2) / stop := by
      rw [hgap]
      exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hs₀ hge')
    _ ≤ real large := hc

end Erdos361.Certificates.LowBandsResidual
