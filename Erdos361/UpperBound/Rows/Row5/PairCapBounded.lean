module

public import Erdos361.UpperBound.General.OriginalRankReceiver
import Erdos361.Certificates.T7Windows.Sound
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The bounded rank ceilings for the Row 5 and Row 23 pair caps

At each order, choose the least useful repeat arity and the first passing paired rank.
The exact finite checks validate both choices and the rational receiver envelope.
-/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Row5

private def boundedDivisors (D e : ℕ) : List ℕ :=
  (List.range' 2 (e - 1)).filter fun d => e % d == 0 && !(D % d == 0)

/-- The repeat arities up to thirteen suffice for the lower scale charged to a rank. -/
private def boundedArity (D e j : ℕ) : ℕ :=
  ((List.range' 1 13).find? fun k =>
    (boundedDivisors D e).all fun d =>
      Nat.ble (halfSupportRank e d) (k * (j * d / e))).getD 0

/-- The first paired rank passing all quotient tests. The fallback has no occupied pair. -/
private def boundedPairRank (D e : ℕ) : ℕ :=
  let h := (e - 1) / 2
  ((List.range' (h + 1) h).find? fun Q => (List.range' 1 h).all fun j =>
    let k := Q - j
    Nat.blt h k || (boundedDivisors D e).all fun d =>
      Nat.ble (halfSupportRank e d) (j * d / e + k * d / e)).getD (2 * h + 1)

/-- Exact rational form of the bounded-order receiver envelope. -/
private def boundedEnvelopeQ (s lo C : ℚ) (e ν Q : ℕ) (arity : ℕ → ℕ) : ℚ :=
  (s - lo + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν Q),
    (s - max lo ((1 - C) / (arity j : ℚ)))) +
      ((ν - unpairedRankCount ν Q : ℕ) : ℚ) * (s - max lo ((1 - C) / 2))) / e

private def BoundedRankCheck (D : ℕ) (s lo C B : ℚ) (e : ℕ) : Prop :=
  let Q := boundedPairRank D e
  let arity := boundedArity D e
  (e - 1) / 2 + 1 ≤ Q ∧
    (∀ j ∈ Finset.Icc 1 ((e - 1) / 2), 0 < arity j → ClassRepeatRankOK D e j (arity j)) ∧
    ClassPairedRanksOK D e ((e - 1) / 2) Q ∧
    ∀ ν ∈ Finset.Icc 0 ((e - 1) / 2), boundedEnvelopeQ s lo C e ν Q arity ≤ B

private def BoundedClassCheck (D : ℕ) (s lo C B : ℚ) : Prop :=
  ∀ e ∈ Finset.Icc 17 199, Odd e → ¬ e ∣ D → BoundedRankCheck D s lo C B e

private theorem boundedClass420 : BoundedClassCheck 420 (59 / 140) (3 / 70) (1 / 2 - 3 / 70) (1 / 10) := by
  unfold BoundedClassCheck BoundedRankCheck ClassRepeatRankOK ClassPairedRanksOK
  decide +kernel

private theorem boundedClass4620 : BoundedClassCheck 4620 (59 / 140) (1 / 24) (1 / 2 - 1 / 24) (1 / 10) := by
  unfold BoundedClassCheck BoundedRankCheck ClassRepeatRankOK ClassPairedRanksOK
  decide +kernel

private theorem boundedClassSmall : BoundedClassCheck 4620 (59 / 140) (21 / 5000) (23 / 50) (1 / 10) := by
  unfold BoundedClassCheck BoundedRankCheck ClassRepeatRankOK ClassPairedRanksOK
  decide +kernel

private theorem boundedNumeric_of_check {D e ν : ℕ} {s lo C B : ℚ} (h : BoundedRankCheck D s lo C B e)
    (hν : ν ≤ (e - 1) / 2) :
    boundedRankReceiverEnvelope s lo C e ν (boundedPairRank D e) (boundedArity D e) ≤ (B : ℝ) := by
  obtain ⟨_, _, _, hnumeric⟩ := h
  have hnum := hnumeric ν (Finset.mem_Icc.mpr ⟨Nat.zero_le ν, hν⟩)
  have hcast : ((boundedEnvelopeQ s lo C e ν (boundedPairRank D e) (boundedArity D e) : ℚ) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hnum
  simpa only [boundedEnvelopeQ, boundedRankReceiverEnvelope, Rat.cast_div, Rat.cast_add,
    Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one,
    Rat.cast_sum] using hcast

/-- The certified rank data provide the real ceiling needed by the profile theorem. -/
private theorem boundedData_of_check {D e : ℕ} {lo C : ℚ} (h : BoundedRankCheck D (59 / 140) lo C (1 / 10) e) :
    ∃ (Q : ℕ) (arity : ℕ → ℕ), (e - 1) / 2 + 1 ≤ Q ∧
      (∀ j ∈ Finset.Icc 1 ((e - 1) / 2), 0 < arity j → ClassRepeatRankOK D e j (arity j)) ∧
      ClassPairedRanksOK D e ((e - 1) / 2) Q ∧
      ∀ ν ≤ (e - 1) / 2, boundedRankReceiverEnvelope (59 / 140) lo C e ν Q arity ≤ 1 / 10 := by
  have hnum (ν : ℕ) (hν : ν ≤ (e - 1) / 2) := boundedNumeric_of_check h hν
  obtain ⟨hQ, hrepeat, hpair, _⟩ := h
  refine ⟨boundedPairRank D e, boundedArity D e, hQ, hrepeat, hpair, fun ν hν => ?_⟩
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hnum ν hν

/-- Bounded-rank ceiling data on multiples of 420. -/
theorem pairCapBounded420 {e : ℕ} (he₁ : 17 ≤ e) (he₂ : e ≤ 199) (he : Odd e) (hmiss : ¬ e ∣ 420) :
    ∃ (Q : ℕ) (arity : ℕ → ℕ), (e - 1) / 2 + 1 ≤ Q ∧
      (∀ j ∈ Finset.Icc 1 ((e - 1) / 2), 0 < arity j → ClassRepeatRankOK 420 e j (arity j)) ∧
      ClassPairedRanksOK 420 e ((e - 1) / 2) Q ∧
      ∀ ν ≤ (e - 1) / 2, boundedRankReceiverEnvelope (59 / 140) (3 / 70) (1 / 2 - 3 / 70)
        e ν Q arity ≤ 1 / 10 := by
  have h := boundedData_of_check (boundedClass420 e (Finset.mem_Icc.mpr ⟨he₁, he₂⟩) he hmiss)
  push_cast at h
  exact h

/-- Bounded-rank ceiling data on multiples of 4620. -/
theorem pairCapBounded4620 {e : ℕ} (he₁ : 17 ≤ e) (he₂ : e ≤ 199) (he : Odd e)
    (hmiss : ¬ e ∣ 4620) :
    ∃ (Q : ℕ) (arity : ℕ → ℕ), (e - 1) / 2 + 1 ≤ Q ∧
      (∀ j ∈ Finset.Icc 1 ((e - 1) / 2), 0 < arity j → ClassRepeatRankOK 4620 e j (arity j)) ∧
      ClassPairedRanksOK 4620 e ((e - 1) / 2) Q ∧
      ∀ ν ≤ (e - 1) / 2, boundedRankReceiverEnvelope (59 / 140) (1 / 24) (1 / 2 - 1 / 24)
        e ν Q arity ≤ 1 / 10 := by
  have h := boundedData_of_check (boundedClass4620 e (Finset.mem_Icc.mpr ⟨he₁, he₂⟩) he hmiss)
  push_cast at h
  exact h

/-- One bounded-order table covers both truncated small-scale pair caps. -/
theorem pairCapBoundedSmall {e : ℕ} (he₁ : 17 ≤ e) (he₂ : e ≤ 199) (he : Odd e)
    (hmiss : ¬ e ∣ 4620) :
    ∃ (Q : ℕ) (arity : ℕ → ℕ), (e - 1) / 2 + 1 ≤ Q ∧
      (∀ j ∈ Finset.Icc 1 ((e - 1) / 2), 0 < arity j → ClassRepeatRankOK 4620 e j (arity j)) ∧
      ClassPairedRanksOK 4620 e ((e - 1) / 2) Q ∧
      ∀ ν ≤ (e - 1) / 2, boundedRankReceiverEnvelope (59 / 140) (21 / 5000) (23 / 50)
        e ν Q arity ≤ 1 / 10 := by
  have h := boundedData_of_check (boundedClassSmall e (Finset.mem_Icc.mpr ⟨he₁, he₂⟩) he hmiss)
  push_cast at h
  exact h

end Erdos361.Row5

namespace Erdos361.Row23

open Row5

private theorem boundedClassRampLeft :
    BoundedClassCheck 420 (21 / 50) (17 / 2000) (23 / 50) (1 / 10) := by
  unfold BoundedClassCheck BoundedRankCheck ClassRepeatRankOK ClassPairedRanksOK
  decide +kernel

private theorem boundedClassRampRight :
    BoundedClassCheck 420 (71 / 168) (17 / 2000) (23 / 50) (187 / 1848) := by
  unfold BoundedClassCheck BoundedRankCheck ClassRepeatRankOK ClassPairedRanksOK
  decide +kernel

private theorem boundedEnvelope_mix (s t lo C θ : ℝ) (e ν Q : ℕ) (arity : ℕ → ℕ) :
    boundedRankReceiverEnvelope (θ * s + (1 - θ) * t) lo C e ν Q arity =
      θ * boundedRankReceiverEnvelope s lo C e ν Q arity +
        (1 - θ) * boundedRankReceiverEnvelope t lo C e ν Q arity := by
  let D := Finset.Icc 1 (unpairedRankCount ν Q)
  let gap (j : ℕ) : ℝ := max lo ((1 - C) / (arity j : ℝ))
  have hsum : (∑ j ∈ D, (θ * s + (1 - θ) * t - gap j)) =
      θ * (∑ j ∈ D, (s - gap j)) + (1 - θ) * (∑ j ∈ D, (t - gap j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold boundedRankReceiverEnvelope
  change (_ + (∑ j ∈ D, (θ * s + (1 - θ) * t - gap j)) + _) / (e : ℝ) =
    θ * ((_ + (∑ j ∈ D, (s - gap j)) + _) / (e : ℝ)) +
      (1 - θ) * ((_ + (∑ j ∈ D, (t - gap j)) + _) / (e : ℝ))
  rw [hsum]
  ring

/-- The same rank witnesses give the moving ramp bound by interpolation at the two cutoffs. -/
theorem pairCapBoundedRamp {e : ℕ} {s : ℝ} (he₁ : 17 ≤ e) (he₂ : e ≤ 199) (he : Odd e) (hmiss : ¬ e ∣ 420)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) :
    ∃ (Q : ℕ) (arity : ℕ → ℕ), (e - 1) / 2 + 1 ≤ Q ∧
      (∀ j ∈ Finset.Icc 1 ((e - 1) / 2), 0 < arity j → ClassRepeatRankOK 420 e j (arity j)) ∧
      ClassPairedRanksOK 420 e ((e - 1) / 2) Q ∧
      ∀ ν ≤ (e - 1) / 2, boundedRankReceiverEnvelope s (17 / 2000) (23 / 50) e ν Q arity ≤ (5 * s - 1) / 11 := by
  have hleft := boundedClassRampLeft e (Finset.mem_Icc.mpr ⟨he₁, he₂⟩) he hmiss
  have hright := boundedClassRampRight e (Finset.mem_Icc.mpr ⟨he₁, he₂⟩) he hmiss
  have hleftRows := hleft
  obtain ⟨hQ, hrepeat, hpair, _⟩ := hleftRows
  refine ⟨boundedPairRank 420 e, boundedArity 420 e, hQ, hrepeat, hpair, fun ν hν => ?_⟩
  have h₀ := boundedNumeric_of_check hleft hν
  have h₁ := boundedNumeric_of_check hright hν
  push_cast at h₀ h₁
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := Certificates.T7Windows.exists_mix hs₀ hs₁
  rw [hθ, boundedEnvelope_mix]
  nlinarith only [mul_le_mul_of_nonneg_left h₀ hθ₀, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ₁)]

end Erdos361.Row23
