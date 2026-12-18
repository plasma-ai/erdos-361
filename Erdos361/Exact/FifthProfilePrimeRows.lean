module

public import Erdos361.UpperBound.Outer.LowBands.Band5PrimeCertificate
import all Erdos361.UpperBound.Outer.LowBands.Band5Prime
import all Erdos361.UpperBound.Outer.LowBands.Band5PrimeCertificate
import Erdos361.Exact.FifthProfilePrimeHalf
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Additional inequalities for four prime labels on the fifth band -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense Certificates.Band5Transport

/-- Keep the donor fiber at the join, even if the profile cutoff is higher.
A label which completes a triple obeys the half-strip bound. A label with
over half the mass has a twofold tail. -/
theorem fifth_profile_prime_rows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {p : ℕ} [NeZero p] {A : Finset (ZMod p)} {μ z : ZMod p → ℝ}
    {b r : ZMod p} {σ : ZMod p ≃+ ZMod p} (hσ : σ b = 1)
    (hP : StandingProfile U S P a) (ht : 0 ≤ t) (hu : t ≤ 1 / 5) (hat : a ≤ t)
    (hL : LabelProfile U S t p μ z) (hZ : PositiveLabelOnsets U S t p A z)
    (hz₀ : z 0 = a) (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) p ⌊t * n⌋₊ = A)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(4 / 21 : ℝ) * n⌋₊ r).card)
    (hphys : Physical p (band5Labels A σ) (σ r).val t t
      (fun j => μ (σ.symm (j : ZMod p))) (fun j => z (σ.symm (j : ZMod p)))) :
    let B := band5Labels A σ
    let m := fun j : ℕ => μ (σ.symm (j : ZMod p))
    let u := fun j : ℕ => z (σ.symm (j : ZMod p))
    Physical p B (σ r).val t (4 / 21) m u ∧
    (∀ i ∈ B, Completes p B i i → m i ≤ (t - u i) / 2 + u 0 / 4) ∧
    (∀ i ∈ B, t < 2 * m i → ∀ W, Word B W → (2 * i + W.sum) % p = 1 →
      1 ≤ 2 * (t - m i) + (W.map u).sum) := by
  let f (j : ℕ) := σ.symm (j : ZMod p)
  have hf₀ : f 0 = 0 := by simp [f]
  have hσf (j : ℕ) : σ (f j) = j := σ.apply_symm_apply _
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hperiod : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) :=
    hfib.mono fun _ h => ⟨h.1, h.2.1⟩
  have hfA {j : ℕ} (hj : j ∈ band5Labels A σ) : f j ∈ A := (mem_band5Labels.mp hj).2
  have hwm {W : List ℕ} (hW : Word (band5Labels A σ) W) :
      ∀ c ∈ W.map f, c ∈ A := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    exact hfA (hW.2 j hj).2
  have hsum (W : List ℕ) : σ (W.map f).sum = (label p W : ZMod p) := by
    rw [show W.map f = (W.map fun i : ℕ => (i : ZMod p)).map σ.symm from by simp [List.map_map, f],
      ← map_list_sum, ← Nat.cast_list_sum, σ.apply_symm_apply, label, ZMod.natCast_mod]
  refine ⟨⟨ht, hphys.mass_nonneg, hphys.onset_nonneg, hphys.box, hphys.onset,
    hphys.closure, ?_, hphys.pair, hphys.zero, hphys.dense⟩, ?_, ?_⟩
  · intro W hW hw
    have htarget : r + r + (W.map f).sum = b := by
      apply σ.injective
      rw [map_add, map_add, hsum, hw, cast_band5_shiftedTarget, hσ]
      abel
    have htail := band5_halfFull_labelTail hP (by norm_num : (0 : ℝ) ≤ 4 / 21) hp hfib
    have hrow := one_le_tail_add_onsets hP hZ hb (by linarith : (0 : ℝ) ≤ 2 * (4 / 21) - a)
      htail (W.map f) (hwm hW) htarget
    change 1 - 2 * (4 / 21) + z (f 0) ≤ (W.map (z ∘ f)).sum
    rw [hf₀, hz₀, ← List.map_map]
    linarith
  · rintro i hi ⟨c, hc, d, hd, e, he, hcomp⟩
    change μ (f i) ≤ (t - z (f i)) / 2 + z (f 0) / 4
    rw [hf₀, hz₀]
    refine fifth_profile_prime_half hP ht hu hp hL hZ (hfA hi) hA hb hperiod ?_
    refine ⟨[f c, f d, f e], by simp, ?_, ?_⟩
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact hfA hc
      · exact hfA hd
      · exact hfA he
    · apply σ.injective
      simp only [List.sum_cons, List.sum_nil, add_zero, map_add, map_sub, hσf, hσ]
      have hcast := congrArg (fun k : ℕ => (k : ZMod p)) hcomp
      rw [ZMod.natCast_mod] at hcast
      push_cast at hcast
      rw [eq_sub_iff_add_eq]
      convert hcast using 1
      ring
  · intro i hi hd W hW hw
    change t < 2 * μ (f i) at hd
    change 1 ≤ 2 * (t - μ (f i)) + (W.map (z ∘ f)).sum
    rw [← List.map_map]
    have htarget : 2 • f i + (W.map f).sum = b := by
      apply σ.injective
      rw [map_add, two_smul, map_add, hσf, hsum, hσ, label, ZMod.natCast_mod]
      have hcast := congrArg (fun k : ℕ => (k : ZMod p)) hw
      rw [ZMod.natCast_mod] at hcast
      push_cast at hcast
      rwa [two_mul, ← Nat.cast_list_sum] at hcast
    by_contra! hlt
    let δ := (1 - (2 * (t - μ (f i)) + ((W.map f).map z).sum)) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have htail := dense_labelTail_of_two_le hP hp ht (hperiod.mono fun _ h => h.2)
      hL hd (h := 2) le_rfl hδ
    simp only [Nat.cast_ofNat, sub_self, zero_mul, zero_add] at htail
    have hC : 0 ≤ 2 * (t - μ (f i)) + δ := by
      dsimp [f]
      linarith [hphys.box i hi, hphys.onset_nonneg i hi]
    have hrow := one_le_tail_add_onsets hP hZ hb hC htail (W.map f) (hwm hW) htarget
    dsimp [δ] at hrow
    linarith

end Erdos361.Reciprocal
