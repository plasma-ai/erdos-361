module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Kneser bound for two level sets on the long third interval -/

@[expose] public section

open OpenMathAgents
open scoped Pointwise

namespace Erdos361.Reciprocal

/-- In a proper stabilizer quotient the image of the half-sized set
occupies a strict majority. For the full quotient the order is at least nine. -/
theorem long_third_kneser {e : ℕ} [NeZero e] {C A B : Finset (ZMod e)} {b : ZMod e}
    (he : 9 ≤ e) (hc : 2 * C.card + 1 = e) (hA : A.Nonempty) (hB : B.Nonempty)
    (hmiss : ∀ i ∈ A, ∀ j ∈ B, ∀ c ∈ C, c + (i + j) ≠ b) :
    3 * (A.card + B.card) ≤ 2 * e := by
  let X : Fin 3 → Finset (ZMod e) := ![C, A, B]
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  have hX (i : Fin 3) : (X i).Nonempty := by
    fin_cases i <;> first | exact hC | exact hA | exact hB
  have hb : b ∉ sumFinset X := by
    change b ∉ 0 + C + A + B
    rw [zero_add, add_assoc]
    intro h
    obtain ⟨c, hc', x, hx, rfl⟩ := Finset.mem_add.mp h
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp hx
    exact hmiss i hi j hj c hc' rfl
  obtain ⟨d, hd, hd₀, -, -, -, hsum, hsize⟩ :=
    Shared.kneserZModQuotient e 3 X (by decide) hX
  let π : ZMod e → ZMod d := ZMod.cast
  have h := hsum b hb
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at h
  change (C.image π).card + ((A.image π).card + (B.image π).card) + 2 ≤ d + 3 at h
  have hrank : 3 * ((A.image π).card + (B.image π).card) ≤ 2 * d := by
    rcases (Nat.le_of_dvd (by omega : 0 < e) hd).eq_or_lt with rfl | hlt
    · simp only [π, ZMod.cast_id', Finset.image_id] at h ⊢
      omega
    have hodd : Odd e := ⟨C.card, hc.symm⟩
    obtain ⟨k, hk⟩ := Odd.of_dvd_nat hodd hd
    have hmajor : d < 2 * (C.image π).card := by
      by_contra! hle
      have hsmall := Nat.mul_le_mul_right e (show 2 * (C.image π).card + 1 ≤ d by omega)
      have hlarge := congrArg (fun i : ℕ => i * d) hc
      have hsizeC : C.card * d ≤ (C.image π).card * e := hsize 0
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm d e] at hsmall
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hlarge
      omega
    have hA' := Finset.card_pos.mpr (hA.image π)
    have hB' := Finset.card_pos.mpr (hB.image π)
    omega
  have hsizeA : A.card * d ≤ (A.image π).card * e := hsize 1
  have hsizeB : B.card * d ≤ (B.image π).card * e := hsize 2
  apply Nat.le_of_mul_le_mul_right _ hd₀
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm e d]
  refine (Nat.mul_le_mul_left 3 (Nat.add_le_add hsizeA hsizeB)).trans ?_
  rw [← Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right e hrank

end Erdos361.Reciprocal
