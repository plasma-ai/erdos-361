module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.Exact.FifthProfileResidualData
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The alternatives at the fifth-band join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- When all missing orders below 28 are sparse, retain the
fivefold omission as well as its support for the strict comparison. -/
def FifthSparseTop (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  (∀ q : ℕ, 0 < q → q < 28 → ∀ᶠ n : ℕ in U, q ∣ leastPositive (S n) → ¬ q ∣ n →
    ∀ r : ZMod q, 2 * (windowFiber (S n) (leastPositive (S n)) q ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
      leastPositive (S n) / q) ∧
  ∃ d, 0 < d ∧ d < 52 ∧ ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
    Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
    ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d)

private theorem fifth_sparse_or_large (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (hhalf : ∀ d : ℕ, 0 < d → d < 28 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / d) :
    FifthSparseTop U S ∨ FifthLargeTop U S := by
  -- At the join, five representatives fit within the padding budget.
  have hex (n : ℕ) : ∃ d, n ∉ S n → 0 < leastPositive (S n) →
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ 0 < d ∧
        Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d) := by
    by_cases h : n ∉ S n ∧ 0 < leastPositive (S n)
    · have hbudget : 5 * ⌊(4 / 21 : ℝ) * n⌋₊ < n + leastPositive (S n) := by
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 4 / 21 * n)
        have hlt : ((5 * ⌊(4 / 21 : ℝ) * n⌋₊ : ℕ) : ℝ) < n + leastPositive (S n) := by
          push_cast
          have : (0 : ℝ) < leastPositive (S n) := by exact_mod_cast h.2
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact_mod_cast hlt
      obtain ⟨d, hd⟩ := exists_rowQuotient h.1 (leastPositive_mem h.2) h.2 (by norm_num) hbudget
      exact ⟨d, fun _ _ => hd⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose D hD using hex
  have hq := (hP.omits.and hx).mono fun n h => hD n h.1 h.2
  rcases U.em fun n => 52 ≤ D n with hbig | hsmall
  · refine Or.inr ⟨(hq.and hbig).mono fun n h => ?_, hhalf⟩
    obtain ⟨⟨hdx, hdn, -, hS, hmiss⟩, hd⟩ := h
    exact ⟨D n, hd, hdx, hdn, hS, hmiss⟩
  obtain ⟨d, hd, hconst⟩ := Shared.boundedEventuallyConst U D 51 (hsmall.mono fun n h => by omega)
  have hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ 0 < d ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d) :=
    (hq.and hconst).mono fun _ h => h.2 ▸ h.1
  obtain ⟨_, -, -, hd0, -, -⟩ := hrow.exists
  exact Or.inl ⟨hhalf, d, hd0, by omega, hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

/-- The least missing order with a majority is a special prime or
has a shifted quotient. Otherwise the sparse top split applies. -/
theorem fifth_profile_join (D : FifthProfileData U S P a s) :
    FifthSparseTop U S ∨ FifthLargeTop U S ∨ Band5SpecialFiber U S ∨
      ∃ d e r, Band5ShiftedCase U S d e r ∧ d < 28 := by
  by_cases hhalf : ∀ q : ℕ, 0 < q → q < 28 → ∀ᶠ n : ℕ in U,
      q ∣ leastPositive (S n) → ¬ q ∣ n → ∀ r : ZMod q,
        2 * (windowFiber (S n) (leastPositive (S n)) q ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
          leastPositive (S n) / q
  · rcases fifth_sparse_or_large D.hP D.hx hhalf with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  rcases band5_least_halfFull_cases D.hx with hsparse | ⟨d, hd, r, hfib, hsparse⟩
  · exact (hhalf fun q hq hlt => hsparse q hq (by omega)).elim
  have hd28 : d < 28 := by
    by_contra! h
    exact hhalf fun q hq hlt => hsparse q hq (hlt.trans_le h)
  right; right
  by_cases hprime : d = 11 ∨ d = 13
  · exact Or.inl ⟨d, hprime, r, hfib⟩
  push Not at hprime
  obtain ⟨e, he, hed, hrow⟩ := band5_exists_shifted_quotient D.hP D.hd
    (hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)
  obtain ⟨_, hn, _, _, hdn, -⟩ := (D.hd.and hfib).exists
  have hd420 : ¬ d ∣ 420 := fun h => hdn (h.trans hn)
  exact Or.inr ⟨d, e, r, ⟨hd, hd420, hprime.1, hprime.2, he, hed,
    fun hj => (band5_shifted_divisors hd hd420 (by omega) hed hj).resolve_left (by omega),
    hfib, hsparse, hrow⟩, hd28⟩

end Erdos361.Reciprocal
