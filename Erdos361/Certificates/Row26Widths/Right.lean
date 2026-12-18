module

public import Erdos361.Certificates.Row26Widths.Cover

/-! # Row 26 small-minimum width certificates right of 7/23

The final cell of each small-minimum case supplies the caps on the right. Two exact cases
use a different word on the same support. The original certificates supply support coverage.
-/

@[expose] public section

namespace Erdos361.Certificates.Row26Widths

open MovingWidths

/-- The upper cutoff of row 26. -/
def rightFinish : NQ := NQ.ofFrac 11 36

def rightWord (e b : ℕ) (c : Cell) : Option WordRow :=
  match c.row with
  | none => none
  | some w =>
    if e == 23 && b == 4 && w.word == [17, 20] then
      some { w with word := [17, 21] }
    else if e == 29 && b == 1 && w.word == [20, 25] then
      some { w with word := [20, 26] }
    else some w

def rightCell (e b : ℕ) (c : Cell) : Cell :=
  let row := rightWord e b c
  let labels := c.caps.map Prod.fst
  let replace := c.exact && (match row with | none => true | some w => w.word.all labels.contains)
  { c with s0 := finish, s1 := rightFinish, row := if replace then row else c.row }

def rightCase (e b : ℕ) (cs : List Cell) : List Cell :=
  match cs.reverse with
  | [] => []
  | c :: _ => [rightCell e b c]

/-- The right-hand certificate has the same key as the original small-minimum certificate. -/
def rightCert (e : ℕ) (K : CoreCert) : CoreCert :=
  { K with cases := K.cases.map (rightCase e K.target) }

private theorem rightCell_covers {e b : ℕ} {c : Cell} {E : List ℕ}
    (h : c.covers E = true) : (rightCell e b c).covers E = true := by
  unfold rightCell
  dsimp only
  split_ifs with hr
  · obtain ⟨he, hw⟩ := Bool.and_eq_true_iff.mp hr
    have hwhole : ∀ i ∈ c.caps.map Prod.fst, E.contains i = true := by
      simp only [Cell.covers, he, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
      exact List.all_eq_true.mp h.1.2
    have hword : (match rightWord e b c with
        | none => true
        | some w => w.word.all E.contains) = true := by
      cases hw' : rightWord e b c with
      | none => rfl
      | some w =>
        have hall : w.word.all (c.caps.map Prod.fst).contains = true := by simpa [hw'] using hw
        apply List.all_eq_true.mpr
        intro i hi
        exact hwhole i (by simpa only [List.contains_iff_mem] using List.all_eq_true.mp hall i hi)
    simp only [Cell.covers, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hword⟩
  · exact h

private theorem rightCase_covers {e b : ℕ} {cs : List Cell} {E : List ℕ}
    (h : cs.all (fun c => c.covers E) = true) :
    (rightCase e b cs).all (fun c => c.covers E) = true := by
  unfold rightCase
  cases hcs : cs.reverse with
  | nil => rfl
  | cons c rest =>
    have hc : c ∈ cs := by
      have hc' : c ∈ cs.reverse := by simp [hcs]
      simpa using hc'
    simpa using rightCell_covers (e := e) (b := b) (List.all_eq_true.mp h c hc)

private theorem rightCert_ok_of_cases {e : ℕ} {K : CoreCert}
    (h : coreOK (smallSetting e) start finish K = true)
    (hr : (rightCert e K).cases.all (fun cs => cs.all (cellOK (smallSetting e) K.target K.support) &&
      chainOK finish rightFinish cs) = true) :
    coreOK (smallSetting e) finish rightFinish (rightCert e K) = true := by
  simp only [coreOK, Bool.and_eq_true] at h ⊢
  refine ⟨⟨h.1.1, hr⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro E hE
  obtain ⟨cs, hcs, hcover⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 E hE)
  change ((K.cases.map (rightCase e K.target)).any fun cs => cs.all fun c => c.covers E) = true
  exact List.any_eq_true.mpr ⟨rightCase e K.target cs, List.mem_map.mpr ⟨cs, hcs, rfl⟩,
    rightCase_covers hcover⟩

private def rightCasesOK (p : ℕ × CoreCert) : Bool :=
  (rightCert p.1 p.2).cases.all fun cs =>
    cs.all (cellOK (smallSetting p.1) p.2.target p.2.support) && chainOK finish rightFinish cs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rightCases_ok : smallCerts.all rightCasesOK = true := by
  decide +kernel

/-- Each small-minimum certificate gives one on the right side of `7/23`. -/
theorem rightCert_ok {e : ℕ} {K : CoreCert} (h : (e, K) ∈ smallCerts) :
    coreOK (smallSetting e) finish rightFinish (rightCert e K) = true := by
  have hl : ∀ p ∈ smallCerts, coreOK (smallSetting p.1) start finish p.2 = true :=
    List.all_eq_true.mp smallCerts_ok
  have hr : ∀ p ∈ smallCerts, rightCasesOK p = true := List.all_eq_true.mp rightCases_ok
  exact rightCert_ok_of_cases (hl (e, K) h) (hr (e, K) h)

end Erdos361.Certificates.Row26Widths
