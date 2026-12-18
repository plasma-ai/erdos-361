module

public import Erdos361.Certificates.Row21Widths.Small

/-! # Extended width cells with a constant cap on the zero label -/

@[expose] public section

namespace Erdos361.Certificates.Row21Widths

open MovingWidths Row26Widths

/-- Cap the zero label at 3/10 and subtract (s - 3/10)/3 from the row 21 benchmark. -/
def sideSetting (e : ℕ) : Setting :=
  { setting e with
    zeroCap := ⟨SQ.ofNQ leftCutoff, SQ.ofNat 0⟩
    bench := ⟨SQ.add (setting e).bench.c0 (SQ.ofNQ (NQ.ofFrac 1 10)),
      SQ.sub (setting e).bench.c1 (SQ.ofNQ (NQ.ofFrac 1 3))⟩ }

private def sideCasesOK (p : ℕ × CoreCert) : Bool :=
  !(orders.contains p.1) || (extendCert p.2).cases.all fun cs =>
    cs.all (cellOK (sideSetting p.1) p.2.target p.2.support) && chainOK leftCutoff rightCutoff cs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem side_cases_ok : smallCerts.all sideCasesOK = true := by
  decide +kernel

/-- The extended cells also certify the stronger benchmark with the smaller zero cap. -/
theorem side_extendCert_ok {e : ℕ} {K : CoreCert} (he : e ∈ orders) (hK : (e, K) ∈ smallCerts) :
    coreOK (sideSetting e) leftCutoff rightCutoff (extendCert K) = true := by
  have h := extendCert_ok he hK
  have hc := List.all_eq_true.mp side_cases_ok _ hK
  have he' : orders.contains e = true := by simpa only [List.contains_iff_mem] using he
  simp only [sideCasesOK, he', Bool.not_true, Bool.false_or] at hc
  simp only [coreOK, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, hc⟩, h.2⟩

end Erdos361.Certificates.Row21Widths
