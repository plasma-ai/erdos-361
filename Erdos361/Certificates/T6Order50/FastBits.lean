module

public import Mathlib.Data.Nat.Bitwise
import Lean.Elab.Tactic.Omega

/-! # Bit mask operations for kernel reduction on natural literals -/

@[expose] public section

namespace Erdos361.Certificates.T6Order50

/-- Read one binary digit using natural division and remainder. -/
def readBit (bits i : ℕ) : Bool := decide (bits / 2 ^ i % 2 = 1)

/-- Set one binary digit while preserving the digits below and above it. -/
def markBit (bits i : ℕ) : ℕ := 2 ^ (i + 1) * (bits / 2 ^ (i + 1)) + (2 ^ i + bits % 2 ^ i)

/-- Count the set binary digits below `n`. -/
def countBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, bits => bits % 2 + countBits n (bits / 2)

/-- The arithmetic bit read agrees with `Nat.testBit`. -/
theorem readBit_eq_testBit (bits i : ℕ) : readBit bits i = bits.testBit i := by
  exact Nat.testBit_eq_decide_div_mod_eq.symm

/-- Reading a marked binary mask sets just the designated digit. -/
theorem testBit_markBit (bits i j : ℕ) :
    (markBit bits i).testBit j = (decide (i = j) || bits.testBit j) := by
  have hlow : 2 ^ i + bits % 2 ^ i < 2 ^ (i + 1) := by
    have h := Nat.mod_lt bits (Nat.two_pow_pos i)
    rw [Nat.pow_succ]
    omega
  rw [markBit, Nat.testBit_two_pow_mul_add _ hlow]
  by_cases hj : j < i + 1
  · rw [ite_eq_left hj]
    rcases Nat.lt_or_ge j i with hlt | hge
    · rw [Nat.testBit_two_pow_add_gt hlt, Nat.testBit_mod_two_pow]
      simp [hlt, Nat.ne_of_gt hlt]
    · have he : j = i := by omega
      subst j
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_mod_two_pow]
      simp
  · rw [ite_eq_right hj, Nat.testBit_div_two_pow]
    have he : j - (i + 1) + (i + 1) = j := by omega
    simp [he, show i ≠ j by omega]

/-- The arithmetic rank is the length of the list of set digits. -/
theorem countBits_eq_length (n bits : ℕ) :
    countBits n bits = ((List.range n).filter bits.testBit).length := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    have hcomp : (bits.testBit ∘ Nat.succ) = (bits / 2).testBit := by
      funext i
      exact (Nat.testBit_div_two bits i).symm
    simp only [countBits, List.range_succ_eq_map, List.filter_cons, List.filter_map, hcomp, ih]
    rcases Nat.mod_two_eq_zero_or_one bits with h | h
    · have ht : bits.testBit 0 = false := by simp [Nat.testBit_eq_decide_div_mod_eq, h]
      simp [ht, h]
    · have ht : bits.testBit 0 = true := by simp [Nat.testBit_eq_decide_div_mod_eq, h]
      simp [ht, h, Nat.add_comm]

end Erdos361.Certificates.T6Order50
