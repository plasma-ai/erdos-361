module

public import Erdos361.Exact.FourthProfileElevenTopChecks
public import Erdos361.UpperBound.Rows.Row19.Block
import Mathlib.Tactic.NormNum

/-! # Early-top and block rows at equality on the order-eleven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates Certificates.T4Generator Row19

/-- The four endpoint runs admit smaller auxiliary benchmarks for all the
quarter and high-rate rows. Thus equality suffices at the original cutoff. -/
theorem fourth_eleven_top {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {r : Run}
    (hr : r ∈ [leftCollar0, leftCollar1, leftCollarRepair0, middle10])
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hex : (r.benchmark.val : ℝ) ≤ P r.cutoff.val) {c : Cell} (hc : c ∈ r.cells)
    (hclo : (c.lo.val : ℝ) ≤ a) (hchi : a ≤ c.hi.val) {b : BaseRow} (hb : b ∈ c.base)
    (hf : b.family = .block ∨ b.family = .earlyTop) :
    b.row.Holds c.size (generatorWindows P a r.cutoff.val) := by
  have hok := List.all_eq_true.mp elevenTopRuns_ok r hr
  simp only [elevenTopOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hlt, hcells⟩, hearly⟩, hblock⟩ := hok
  have hB : ((elevenTopBench r.benchmark).val : ℝ) < P r.cutoff.val := by
    refine lt_of_lt_of_le ?_ hex
    exact_mod_cast (NQ.lt_iff _ _).mp hlt
  have hpos : (0 : ℝ) < c.lo.val := by
    have h := (NQ.lt_iff _ _).mp (List.all_eq_true.mp hcells c hc)
    rw [NQ.val_ofNat] at h
    exact_mod_cast h
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  rcases hf with hf | hf
  · have h := List.all_eq_true.mp (List.all_eq_true.mp hblock c hc) b hb
    simp only [hf, decide_true, Bool.not_true, Bool.false_or] at h
    unfold blockRowOK at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact topRow_holds hP h420 elevenQuarter_ok hB hpos hclo hchi h
    split at h
    · rename_i w i _
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
      obtain ⟨⟨⟨hw, hiw⟩, hcoef⟩, h5 | h6⟩ := h
      · exact highRateRow_holds hP h420 highCases5_ok (by norm_num) elevenHigh5_ok hB hpos
          hclo hchi hw hiw hcoef h5
      · exact highRateRow_holds hP h420 highCases6_ok (by norm_num) elevenHigh6_ok hB hpos
          hclo hchi hw hiw hcoef h6
    · simp at h
  · have h := List.all_eq_true.mp (List.all_eq_true.mp hearly c hc) b hb
    simp only [hf, decide_true, Bool.not_true, Bool.false_or] at h
    exact topRow_holds hP h420 elevenEarlyTop_ok hB hpos hclo hchi h

end Erdos361.Reciprocal
