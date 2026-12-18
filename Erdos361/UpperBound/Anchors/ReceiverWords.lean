module

public import Erdos361.UpperBound.Anchors.Receiver
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! # Extend two-slot tails to the mixed receiver words -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Anchors

/-- Each extra long slot shifts the receiver onset by at most the long cutoff. -/
private theorem receiverTail_succ_long (e p q : ℕ) (a t u : ℝ) :
    receiverTail e (p + 1) q a t u = receiverTail e p q a t u + u := by
  unfold receiverTail
  push_cast
  ring

/-- Each extra short slot shifts the receiver onset by at most the short cutoff. -/
private theorem receiverTail_succ_short (e p q : ℕ) (a t u : ℝ) :
    receiverTail e p (q + 1) a t u = receiverTail e p q a t u + t := by
  unfold receiverTail
  push_cast
  ring

/-- Two-fiber tails and the costs of single lifts give the receiver tails for every
word of length at least two. The three pair inputs allow repeated labels. -/
theorem receiverWordTail {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    {v : (ZMod e)ˣ} {A B : Finset (ZMod e)} {a t u : ℝ} (he : e = 39 ∨ e = 51)
    (ha : 0 ≤ a) (hat : a ≤ t) (htu : t ≤ u)
    (hA : ∀ r ∈ A, LabelCost l S e ((↑v⁻¹ : ZMod e) * r) u)
    (hB : ∀ r ∈ B, LabelCost l S e ((↑v⁻¹ : ZMod e) * r) t)
    (hAA : ∀ r ∈ A, ∀ q ∈ A, LabelTail l S e ((↑v⁻¹ : ZMod e) * (r + q))
      (receiverTail e 2 0 a t u))
    (hAB : ∀ r ∈ A, ∀ q ∈ B, LabelTail l S e ((↑v⁻¹ : ZMod e) * (r + q))
      (receiverTail e 1 1 a t u))
    (hBB : ∀ r ∈ B, ∀ q ∈ B, LabelTail l S e ((↑v⁻¹ : ZMod e) * (r + q))
      (receiverTail e 0 2 a t u))
    (p q : ℕ) (hpq : 2 ≤ p + q) (c : ZMod e) (hc : c ∈ p • A + q • B) :
    LabelTail l S e ((↑v⁻¹ : ZMod e) * c) (receiverTail e p q a t u) := by
  suffices hcore : ∀ n p q : ℕ, p + q = n → 2 ≤ p + q → ∀ c : ZMod e, c ∈ p • A + q • B →
      LabelTail l S e ((↑v⁻¹ : ZMod e) * c) (receiverTail e p q a t u) by
    exact hcore (p + q) p q rfl hpq c hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q hn hpq c hc
    by_cases hn₂ : n = 2
    · have htypes : (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 0 ∧ q = 2) := by omega
      rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [zero_nsmul, add_zero, two_nsmul] at hc
        obtain ⟨r, hr, s, hs, rfl⟩ := Finset.mem_add.mp hc
        exact hAA r hr s hs
      · rw [one_nsmul, one_nsmul] at hc
        obtain ⟨r, hr, s, hs, rfl⟩ := Finset.mem_add.mp hc
        exact hAB r hr s hs
      · rw [zero_nsmul, zero_add, two_nsmul] at hc
        obtain ⟨r, hr, s, hs, rfl⟩ := Finset.mem_add.mp hc
        exact hBB r hr s hs
    · rcases p with _ | p
      · obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        rw [add_nsmul, one_nsmul, ← add_assoc] at hc
        obtain ⟨r, hr, s, hs, rfl⟩ := Finset.mem_add.mp hc
        have htail := ih (0 + q) (by omega) 0 q rfl (by omega) r hr
        rw [mul_add, receiverTail_succ_short]
        exact labelTail_add_labelCost (receiverTail_nonneg he ha hat htu (by omega)) htail (hB s hs)
      · rw [show (p + 1) • A + q • B = (p • A + q • B) + A by
          rw [add_nsmul, one_nsmul, add_right_comm (p • A) A (q • B)]] at hc
        obtain ⟨r, hr, s, hs, rfl⟩ := Finset.mem_add.mp hc
        have htail := ih (p + q) (by omega) p q rfl (by omega) r hr
        rw [mul_add, receiverTail_succ_long]
        exact labelTail_add_labelCost (receiverTail_nonneg he ha hat htu (by omega)) htail (hA s hs)

end Erdos361.Anchors
