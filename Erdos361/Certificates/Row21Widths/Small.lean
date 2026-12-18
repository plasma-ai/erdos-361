module

public import Erdos361.Certificates.Row26Widths.Cover

/-! # Width certificates for the five remaining tripled orders of row 21

The small-minimum cells of row 26 have the required caps and word rows. With the row 21
benchmark, their outer cells extend over the full cutoff range of row 21.
-/

@[expose] public section

namespace Erdos361.Certificates.Row21Widths

open MovingWidths Row26Widths

/-- The five orders left by the saturated and order-eight comparisons. -/
def orders : List ℕ := [13, 16, 18, 19, 24]

/-- The least cutoff of row 21. -/
def leftCutoff : NQ := NQ.ofFrac 3 10

/-- The greatest cutoff of row 21. -/
def rightCutoff : NQ := NQ.ofFrac 43 140

/-- Use the small-minimum heights and cap on the zero label with the row 21 benchmark. -/
def setting (e : ℕ) : Setting :=
  { smallSetting e with bench :=
    ⟨SQ.negate (SQ.ofNQ (NQ.ofFrac (3 * e) 55)), SQ.ofNQ (NQ.ofFrac (4 * e) 11)⟩ }

def extendCell (c : Cell) : Cell :=
  { c with s0 := if NQ.le c.s0 start then leftCutoff else c.s0,
           s1 := if NQ.le finish c.s1 then rightCutoff else c.s1 }

/-- Use the original certificate with the outer cells extended to the cutoffs of row 21. -/
def extendCert (K : CoreCert) : CoreCert :=
  { K with cases := K.cases.map (List.map extendCell) }

private def casesOK (p : ℕ × CoreCert) : Bool :=
  !(orders.contains p.1) || (extendCert p.2).cases.all fun cs =>
    cs.all (cellOK (setting p.1) p.2.target p.2.support) && chainOK leftCutoff rightCutoff cs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cases_ok : smallCerts.all casesOK = true := by
  decide +kernel

/-- The extended cells pass on the full interval and inherit the original support coverage. -/
theorem extendCert_ok {e : ℕ} {K : CoreCert} (he : e ∈ orders) (hK : (e, K) ∈ smallCerts) :
    coreOK (setting e) leftCutoff rightCutoff (extendCert K) = true := by
  have h := List.all_eq_true.mp smallCerts_ok _ hK
  have hc := List.all_eq_true.mp cases_ok _ hK
  have he' : orders.contains e = true := by simpa only [List.contains_iff_mem] using he
  simp only [casesOK, he', Bool.not_true, Bool.false_or] at hc
  simp only [coreOK, Bool.and_eq_true] at h ⊢
  refine ⟨⟨h.1.1, hc⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro E hE
  obtain ⟨cs, hcs, hcover⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 E hE)
  change ((K.cases.map (List.map extendCell)).any fun cs => cs.all fun c => c.covers E) = true
  refine List.any_eq_true.mpr ⟨cs.map extendCell, List.mem_map.mpr ⟨cs, hcs, rfl⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨original, horiginal, hcell⟩ := List.mem_map.mp hc
  subst c
  exact List.all_eq_true.mp hcover original horiginal

end Erdos361.Certificates.Row21Widths
