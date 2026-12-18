module

public import Erdos361.Certificates.Kernel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Basic.Real.Basic

/-! # Receiver rows for saturated supports at orders eleven and thirteen -/

@[expose] public section

namespace Erdos361.Certificates.Cert6C

/-- A box, tail, deficit or receiver row, or the refinement for the zero label. -/
inductive Row where
  | cap (label : ℕ)
  | tail (word : List ℕ)
  | deficit (word : List ℕ)
  | receiver (word : List ℕ)
  | denseZero

/-- The mass slots counted by the row, with repetitions retained. -/
def Row.slots : Row → List ℕ
  | .cap r => [r]
  | .tail w | .receiver w => w
  | .deficit w => 0 :: w
  | .denseZero => [0]

/-- The complement of the word sum relative to target `e - 1`. -/
def complement (e : ℕ) (w : List ℕ) : ℕ :=
  (e - 1 + e - (w.sum % e)) % e

/-- The receiver rows at a fixed cutoff, including a bound on the zero label. -/
structure ReceiverRows (e : ℕ) (T Q : List ℕ) (s lo C zeroBound : ℝ) (m : ℕ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ m r
  cap : ∀ r, r ∈ 0 :: Q → m r ≤ s - lo
  tail : ∀ w : List ℕ, 1 ≤ w.length → w.length ≤ 8 → (∀ r ∈ w, r ∈ Q) →
    complement e w ∈ T → (w.map m).sum ≤ (w.length : ℝ) * s - 1 + C
  deficit : ∀ w : List ℕ, 1 ≤ w.length → w.length ≤ 8 → (∀ r ∈ w, r ∈ Q) →
    w.sum % e = e - 1 → m 0 + (w.map m).sum ≤ s +
      max 0 ((w.length : ℝ) * s - 1) + max 0 (C - s)
  receiver : ∀ (r : ℕ) (w : List ℕ), 2 ≤ (r :: w).length → (r :: w).length ≤ 8 →
    (∀ t ∈ r :: w, t ∈ Q) → (r :: w).sum % e = e - 1 → r ∈ T →
    ((r :: w).map m).sum ≤ ((r :: w).length : ℝ) * s - 1 +
      max 0 (C - s) + max 0 (1 - (((r :: w).length : ℝ) - 1) * s - lo)
  denseZero : m 0 ≤ zeroBound

/-- The receiver rows at the cutoff `11/26`. -/
abbrev OldRows (e : ℕ) (T Q : List ℕ) (lo C : ℝ) (m : ℕ → ℝ) : Prop :=
  ReceiverRows e T Q (11 / 26) lo C (if e = 11 then 11 / 26 - 1 / 13 else max 0 (11 / 26 - lo)) m

/-- The receiver rows depend only on membership in the two supports. -/
theorem receiverRows_of_toFinset {e : ℕ} {t q t' q' : List ℕ} {s lo C zeroBound : ℝ} {m : ℕ → ℝ}
    (ht : t.toFinset = t'.toFinset) (hq : q.toFinset = q'.toFinset)
    (h : ReceiverRows e t q s lo C zeroBound m) : ReceiverRows e t' q' s lo C zeroBound m := by
  have hT (r : ℕ) : r ∈ t' ↔ r ∈ t := by
    simpa only [List.mem_toFinset] using (show r ∈ t'.toFinset ↔ r ∈ t.toFinset by rw [ht])
  have hQ (r : ℕ) : r ∈ q' ↔ r ∈ q := by
    simpa only [List.mem_toFinset] using (show r ∈ q'.toFinset ↔ r ∈ q.toFinset by rw [hq])
  refine ⟨h.nonneg, ?_, ?_, ?_, ?_, h.denseZero⟩
  · intro r hr
    exact h.cap r (List.mem_cons.mpr ((List.mem_cons.mp hr).imp_right (hQ r).mp))
  · intro w h₁ h₈ hmem htail
    exact h.tail w h₁ h₈ (fun r hr => (hQ r).mp (hmem r hr)) ((hT _).mp htail)
  · intro w h₁ h₈ hmem htarget
    exact h.deficit w h₁ h₈ (fun r hr => (hQ r).mp (hmem r hr)) htarget
  · intro r w h₂ h₈ hmem htarget hr
    exact h.receiver r w h₂ h₈ (fun r hr => (hQ r).mp (hmem r hr)) htarget ((hT r).mp hr)

end Erdos361.Certificates.Cert6C
