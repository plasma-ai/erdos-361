module

public import Erdos361.Certificates.Cert6C.Domain
public import Erdos361.Certificates.Row6PairCap.Rows
import Erdos361.Certificates.Row6PairCap.NineData
import Erdos361.Certificates.Row6PairCap.ReceiverK0
import Erdos361.Certificates.Row6PairCap.ReceiverK25
import Erdos361.Certificates.Row6PairCap.Sound
import Mathlib.Tactic.NormNum

/-! # The row 6 receiver caps at orders nine and thirteen

At order thirteen, every half support and positive support of the classes `(1/25, 149/320)` and
`(0, 37/84)` has a checked branch, so the receiver rows bound the masses by `13 · 3/28`. At order nine, every half
support missing the target `3` and every positive support has a checked branch, so the rows
bound the shifted masses by `6/7`. -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.Row6PairCap

open Cert6C (Branch blockOK domainOK halfSupports eligible exists_branch_of_coverOK)

/-- Half supports of order nine containing zero and missing their reflection through the
target `3`. -/
def nineSupports : Finset (Finset ℕ) :=
  (Finset.range 9).powerset.filter fun T =>
    0 ∈ T ∧ T.card = 4 ∧ ∀ r ∈ T, (3 + 9 - r) % 9 ∉ T

/-- The nonzero order-nine labels outside the reflection of the half support. -/
def nineEligible (T : Finset ℕ) : Finset ℕ :=
  (Finset.range 9).filter fun r => r ≠ 0 ∧ (3 + 9 - r) % 9 ∉ T

/-- The receiver rows depend only on the membership of the two supports. -/
theorem receiverRows_of_toFinset {e : ℕ} {t q t' q' : List ℕ} {l C : ℝ} {m : ℕ → ℝ}
    (ht : t.toFinset = t'.toFinset) (hq : q.toFinset = q'.toFinset)
    (h : ReceiverRows e t q l C m) : ReceiverRows e t' q' l C m := by
  have hT (r : ℕ) : r ∈ t' ↔ r ∈ t := by
    simpa only [List.mem_toFinset] using (show r ∈ t'.toFinset ↔ r ∈ t.toFinset by rw [ht])
  have hQ (r : ℕ) : r ∈ q' ↔ r ∈ q := by
    simpa only [List.mem_toFinset] using (show r ∈ q'.toFinset ↔ r ∈ q.toFinset by rw [hq])
  refine ⟨h.nonneg, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact h.cap r (List.mem_cons.mpr ((List.mem_cons.mp hr).imp_right (hQ r).mp))
  · intro w h₁ h₈ hmem htail
    exact h.tail w h₁ h₈ (fun r hr => (hQ r).mp (hmem r hr)) ((hT _).mp htail)
  · intro w h₁ h₈ hmem htarget
    exact h.deficit w h₁ h₈ (fun r hr => (hQ r).mp (hmem r hr)) htarget
  · intro r w h₂ h₈ hmem htarget hr
    exact h.receiver r w h₂ h₈ (fun r hr => (hQ r).mp (hmem r hr)) htarget ((hT r).mp hr)

/-- The order-nine rows depend only on the membership of the two supports. -/
private theorem nineRows_of_toFinset {t q t' q' : List ℕ} {m : ℕ → ℝ}
    (ht : t.toFinset = t'.toFinset) (hq : q.toFinset = q'.toFinset)
    (h : NineRows t q m) : NineRows t' q' m := by
  have hT (r : ℕ) : r ∈ t' ↔ r ∈ t := by
    simpa only [List.mem_toFinset] using (show r ∈ t'.toFinset ↔ r ∈ t.toFinset by rw [ht])
  have hQ (r : ℕ) : r ∈ q' ↔ r ∈ q := by
    simpa only [List.mem_toFinset] using (show r ∈ q'.toFinset ↔ r ∈ q.toFinset by rw [hq])
  refine ⟨h.nonneg, h.capZero, fun r hr => h.cap r ((hQ r).mp hr), ?_, ?_⟩
  · intro w h₁ h₈ hmem htail
    exact h.tail w h₁ h₈ (fun r hr => (hQ r).mp (hmem r hr)) ((hT _).mp htail)
  · intro w h₁ h₈ hmem htarget
    exact h.deficit w h₁ h₈ (fun r hr => (hQ r).mp (hmem r hr)) htarget

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Domain coverage of the order-thirteen table of the class `(1/25, 149/320)`. -/
private theorem coverK25 : domainOK 13 receiverK25 = true := by decide +kernel

/-- **The order-thirteen receiver cap** for the class `(1/25, 149/320)`. -/
theorem receiverCapK25 {T Q : Finset ℕ} {m : ℕ → ℝ} (hT : T ∈ halfSupports 13)
    (hQ : Q ⊆ eligible 13 T) (h : ReceiverRows 13 T.toList Q.toList (1 / 25) (149 / 320) m) :
    ∑ r ∈ insert 0 Q, m r ≤ (13 : ℝ) * (3 / 28) := by
  obtain ⟨block, hb, t, q, rows, hmem, ht, hq⟩ :=
    exists_branch_of_coverOK (by decide) (by decide) coverK25 receiverK25_cover hT hQ
  have hrows : ReceiverRows 13 t q (⟨1, 24⟩ : NQ).val (⟨149, 319⟩ : NQ).val m := by
    refine receiverRows_of_toFinset (t := T.toList) (q := Q.toList) (by simpa using ht.symm)
      (by simpa using hq.symm) ?_
    norm_num [NQ.val, NQ.den]
    exact h
  have hblock := List.all_eq_true.mp receiverK25_ok block hb
  simpa only [hq, Nat.cast_ofNat] using
    receiverOK_sound (List.all_eq_true.mp hblock _ hmem) hrows

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Domain coverage of the order-thirteen table of the class `(0, 37/84)`. -/
private theorem coverK0 : domainOK 13 receiverK0 = true := by decide +kernel

/-- **The order-thirteen receiver cap** for the class `(0, 37/84)`. -/
theorem receiverCapK0 {T Q : Finset ℕ} {m : ℕ → ℝ} (hT : T ∈ halfSupports 13)
    (hQ : Q ⊆ eligible 13 T) (h : ReceiverRows 13 T.toList Q.toList 0 (37 / 84) m) :
    ∑ r ∈ insert 0 Q, m r ≤ (13 : ℝ) * (3 / 28) := by
  obtain ⟨block, hb, t, q, rows, hmem, ht, hq⟩ :=
    exists_branch_of_coverOK (by decide) (by decide) coverK0 receiverK0_cover hT hQ
  have hrows : ReceiverRows 13 t q (⟨0, 0⟩ : NQ).val (⟨37, 83⟩ : NQ).val m := by
    refine receiverRows_of_toFinset (t := T.toList) (q := Q.toList) (by simpa using ht.symm)
      (by simpa using hq.symm) ?_
    norm_num [NQ.val, NQ.den]
    exact h
  have hblock := List.all_eq_true.mp receiverK0_ok block hb
  simpa only [hq, Nat.cast_ofNat] using
    receiverOK_sound (List.all_eq_true.mp hblock _ hmem) hrows

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every order-nine half support and positive support has a branch of the table. -/
private theorem nineCover : ∀ T ∈ nineSupports, ∀ Q ∈ (nineEligible T).powerset,
    ∃ b ∈ nineTable, b.1.toFinset = T ∧ b.2.1.toFinset = Q := by
  decide +kernel

/-- **The order-nine cap.** The shifted zero mass and the positive labels of a half support
missing the target `3` sum to at most `6/7`. -/
theorem nineCap {T Q : Finset ℕ} {m : ℕ → ℝ} (hT : T ∈ nineSupports) (hQ : Q ⊆ nineEligible T)
    (h : NineRows T.toList Q.toList m) : ∑ r ∈ insert 0 Q, m r ≤ 6 / 7 := by
  obtain ⟨⟨t, q, rows⟩, hb, ht, hq⟩ := nineCover T hT Q (Finset.mem_powerset.mpr hQ)
  have hrows : NineRows t q m :=
    nineRows_of_toFinset (by simpa using ht.symm) (by simpa using hq.symm) h
  have hok := List.all_eq_true.mp nineTable_ok _ hb
  simpa only [hq] using nineOK_sound hok hrows

end Erdos361.Certificates.Row6PairCap
