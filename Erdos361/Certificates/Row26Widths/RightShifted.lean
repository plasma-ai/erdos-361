module

public import Erdos361.Certificates.Row26Widths.Right

/-! # Shifted tripled-core certificates right of 7/23

The original support cover extends to the right. Six cases at orders 23
and 29 charge a two-letter word on the full support and drop a cap on
each proper subset.
-/

@[expose] public section

namespace Erdos361.Certificates.Row26Widths

open MovingWidths

def rightShiftedCase (cs : List Cell) : List Cell :=
  match cs.reverse with
  | [] => []
  | c :: _ => [{ c with s0 := finish, s1 := rightFinish }]

def fullAndMissing (c : Cell) (word : List ℕ) : List (List Cell) :=
  [{ c with row := some ⟨word, false, 2⟩, exact := true }] ::
    (List.range c.caps.length).map fun i => [{ c with caps := c.caps.eraseIdx i }]

def repair (K : CoreCert) (word : List ℕ) : CoreCert :=
  { K with cases := (rightShiftedCase (K.cases.headD [])).flatMap (fullAndMissing · word) }

def repairedCores : List (ℕ × CoreCert) :=
  [(23, repair shifted23_5 [17, 20]), (23, repair shifted23_6 [1, 6]),
   (29, repair shifted29_6 [20, 25]), (29, repair shifted29_7 [1, 3]),
   (29, repair shifted29_8 [1, 6]), (29, repair shifted29_9 [1, 9])]

def sameCore (e : ℕ) (K : CoreCert) (p : ℕ × CoreCert) : Bool :=
  p.1 == e && (p.2.target == K.target && p.2.support == K.support)

/-- The right-hand certificate with the same target and core labels. -/
def rightShiftedCert (e : ℕ) (K : CoreCert) : CoreCert :=
  { K with cases := match repairedCores.find? (sameCore e K) with
      | some p => p.2.cases
      | none => K.cases.map rightShiftedCase }

private theorem rightShiftedCase_covers {cs : List Cell} {E : List ℕ}
    (h : cs.all (fun c => c.covers E) = true) :
    (rightShiftedCase cs).all (fun c => c.covers E) = true := by
  unfold rightShiftedCase
  cases hcs : cs.reverse with
  | nil => rfl
  | cons c rest =>
    have hc : c ∈ cs := by
      have hc' : c ∈ cs.reverse := by simp [hcs]
      simpa using hc'
    simpa [Cell.covers] using List.all_eq_true.mp h c hc

private def rightShiftedCheck (p : ℕ × CoreCert) : Bool :=
  (rightShiftedCert p.1 p.2).cases.all fun cs =>
    cs.all (cellOK (shiftedSetting p.1) p.2.target p.2.support) &&
      chainOK finish rightFinish cs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightShiftedChecks_ok : shiftedCerts.all rightShiftedCheck = true := by
  decide +kernel

private theorem repairedCores_ok :
    repairedCores.all (fun p => coreOK (shiftedSetting p.1) finish rightFinish p.2) = true := by
  decide +kernel

/-- The transformed certificates retain support coverage on the right-hand cutoff interval. -/
theorem rightShiftedCert_ok {e : ℕ} {K : CoreCert} (hp : (e, K) ∈ shiftedCerts) :
    coreOK (shiftedSetting e) finish rightFinish (rightShiftedCert e K) = true := by
  cases hfind : repairedCores.find? (sameCore e K) with
  | some p =>
    have h := List.all_eq_true.mp repairedCores_ok p (List.mem_of_find?_eq_some hfind)
    have hkey := List.find?_some (p := sameCore e K) hfind
    simp only [sameCore, Bool.and_eq_true, beq_iff_eq] at hkey
    obtain ⟨he, hb, hC⟩ := hkey
    simpa only [rightShiftedCert, hfind, coreOK, he, hb, hC] using h
  | none =>
    have hr := List.all_eq_true.mp rightShiftedChecks_ok (e, K) hp
    have h := List.all_eq_true.mp shiftedCerts_ok (e, K) hp
    simp only [rightShiftedCheck, rightShiftedCert, hfind] at hr
    simp only [rightShiftedCert, hfind, coreOK, Bool.and_eq_true] at h ⊢
    refine ⟨⟨h.1.1, hr⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro E hE
    obtain ⟨cs, hcs, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 E hE)
    exact List.any_eq_true.mpr ⟨rightShiftedCase cs, List.mem_map.mpr ⟨cs, hcs, rfl⟩,
      rightShiftedCase_covers hc⟩

end Erdos361.Certificates.Row26Widths
