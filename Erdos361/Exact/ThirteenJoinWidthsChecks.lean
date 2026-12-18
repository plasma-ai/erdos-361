module

public import Erdos361.Certificates.Row26Widths.RightShifted

/-! # Width cells at the order-thirteen transition -/

@[expose] public section

namespace Erdos361.Certificates.Row26Widths

open MovingWidths

private def smallCheck (p : ℕ × CoreCert) : Bool :=
  let st := smallSetting p.1
  (rightCert p.1 p.2).cases.all fun cs => cs.all fun c =>
    let cost := SQ.nsmul c.divisor (st.bench.at rightFinish)
    let load := c.load st rightFinish
    !SQ.le cost load || (p.1 == 13 && c.coeff 0 == 0 && SQ.le load cost)

private def shiftedCheck (p : ℕ × CoreCert) : Bool :=
  let st := shiftedSetting p.1
  (rightShiftedCert p.1 p.2).cases.all fun cs => cs.all fun c =>
    !SQ.le (SQ.nsmul c.divisor (st.bench.at rightFinish)) (c.load st rightFinish)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem small_checks : smallCerts.all smallCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem shifted_checks : shiftedCerts.all shiftedCheck = true := by decide +kernel

/-- The only tight cell has order thirteen and does not charge zero in its row. -/
theorem small_join_check {e : ℕ} {K : CoreCert} (hp : (e, K) ∈ smallCerts) :
    ∀ cs ∈ (rightCert e K).cases, ∀ c ∈ cs,
      SQ.le (SQ.nsmul c.divisor ((smallSetting e).bench.at rightFinish))
        (c.load (smallSetting e) rightFinish) = true →
      e = 13 ∧ c.coeff 0 = 0 ∧ SQ.le (c.load (smallSetting e) rightFinish)
        (SQ.nsmul c.divisor ((smallSetting e).bench.at rightFinish)) = true := by
  have hc := List.all_eq_true.mp small_checks _ hp
  simp only [smallCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, beq_iff_eq] at hc
  intro cs hcs c hcc ht
  rcases hc cs hcs c hcc with h | ⟨⟨he, hz⟩, hl⟩
  · exact (Bool.false_ne_true (h.symm.trans ht)).elim
  · exact ⟨he, hz, hl⟩

/-- Every shifted cell lies strictly below the benchmark. -/
theorem shifted_join_check {e : ℕ} {K : CoreCert} (hp : (e, K) ∈ shiftedCerts) :
    ∀ cs ∈ (rightShiftedCert e K).cases, ∀ c ∈ cs,
      SQ.le (SQ.nsmul c.divisor ((shiftedSetting e).bench.at rightFinish))
        (c.load (shiftedSetting e) rightFinish) = false := by
  simpa only [shiftedCheck, List.all_eq_true, Bool.not_eq_true'] using
    List.all_eq_true.mp shifted_checks _ hp

end Erdos361.Certificates.Row26Widths
