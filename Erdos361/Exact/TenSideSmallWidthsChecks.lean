module

public import Erdos361.Certificates.Row26Widths.RightShifted

/-! # Tight width cells on both pieces of the order-thirteen ramp -/

@[expose] public section

namespace Erdos361.Certificates.Row26Widths

open MovingWidths

/-- If any endpoint is tight then the prescribed order is necessary
and the word must leave the zero label unused. -/
def tenSideCheck (st : Setting) (K : CoreCert) (order : ℕ) : Bool :=
  K.cases.all fun cs => cs.all fun c => [c.s0, c.s1].all fun q =>
    !SQ.le (SQ.nsmul c.divisor (st.bench.at q)) (c.load st q) ||
      (st.order == order && c.coeff 0 == 0)

theorem tenSideCheck_sound {st : Setting} {K : CoreCert} {order : ℕ}
    (h : tenSideCheck st K order = true) {cs : List Cell} (hcs : cs ∈ K.cases)
    {c : Cell} (hc : c ∈ cs) {q : NQ} (hq : q ∈ [c.s0, c.s1])
    (he : SQ.le (SQ.nsmul c.divisor (st.bench.at q)) (c.load st q) = true) :
    st.order = order ∧ c.coeff 0 = 0 := by
  have hq' := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h cs hcs) c hc) q hq
  simpa only [he, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] using hq'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tenSide_small_checks : smallCerts.all (fun p =>
    tenSideCheck (smallSetting p.1) p.2 13 &&
      tenSideCheck (smallSetting p.1) (rightCert p.1 p.2) 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tenSide_shifted_checks : shiftedCerts.all (fun p =>
    tenSideCheck (shiftedSetting p.1) p.2 0 &&
      tenSideCheck (shiftedSetting p.1) (rightShiftedCert p.1 p.2) 0) = true := by decide +kernel

end Erdos361.Certificates.Row26Widths
