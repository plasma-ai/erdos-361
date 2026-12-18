module

public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.UpperBound.Outer.LowBands.Band5Through33.Top37
import Erdos361.UpperBound.Outer.LowBands.Band5Through27.Top29
import Erdos361.UpperBound.Outer.LowBands.Band5Through27.Top31
import Erdos361.UpperBound.Outer.LowBands.Band5Through27.Top32
import Erdos361.UpperBound.Outer.LowBands.Band5Through27.Top33
import Erdos361.UpperBound.Outer.LowBands.Band5Through33.Top34
import Erdos361.UpperBound.Outer.LowBands.Band5Through33.Top36
import Erdos361.UpperBound.Shared.Triples

/-! # Band 5 top quotients with sparse fibers through order 27 -/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Sparse fibers through order 27 suffice for the bounded top quotients. -/
theorem band5_top_cases_through27 (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (hhalf : ∀ d : ℕ, 0 < d → d < 28 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / d) :
    P (4 / 21) ≤ 1 / 42 ∨
      ∀ᶠ n : ℕ in U, ∃ d, 52 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d) := by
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
  · refine Or.inr ((hq.and hbig).mono fun n h => ?_)
    obtain ⟨⟨hdx, hdn, -, hS, hmiss⟩, hd⟩ := h
    exact ⟨D n, hd, hdx, hdn, hS, hmiss⟩
  obtain ⟨d, hd, hconst⟩ := Shared.boundedEventuallyConst U D 51 (hsmall.mono fun n h => by omega)
  have hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ 0 < d ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d) :=
    (hq.and hconst).mono fun _ h => h.2 ▸ h.1
  obtain ⟨_, -, -, hd0, -, -⟩ := hrow.exists
  rcases lt_or_ge d 28 with hd28 | hd28
  · exact Or.inl (band5_sparse_top_le hP hn hx hd0 (by omega)
      (hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.1⟩) (hhalf d hd0 hd28))
  have hrow' : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d) :=
    hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have h28 : d ≠ 28 := by
    intro h
    subst d
    obtain ⟨_, hdiv, _, hmiss, _⟩ := (hn.and hrow').exists
    exact hmiss ((by decide : 28 ∣ 420).trans hdiv)
  by_cases h29 : d = 29
  · subst d
    exact Or.inl (band5_top29_le hP ha hrow')
  have h30 : d ≠ 30 := by
    intro h
    subst d
    obtain ⟨_, hdiv, _, hmiss, _⟩ := (hn.and hrow').exists
    exact hmiss ((by decide : 30 ∣ 420).trans hdiv)
  by_cases h31 : d = 31
  · subst d
    exact Or.inl (band5_top31_le hP ha hrow')
  by_cases h32 : d = 32
  · subst d
    exact Or.inl (band5_top32_le hP ha hn hrow')
  by_cases h33 : d = 33
  · subst d
    exact Or.inl (band5_top33_le hP ha hn hx hrow' (hhalf 11 (by decide) (by decide)))
  by_cases h34 : d = 34
  · subst d
    exact Or.inl (band5_top34_le hP ha hn hrow')
  have h35 : d ≠ 35 := by
    intro h
    subst d
    obtain ⟨_, hdiv, _, hmiss, _⟩ := (hn.and hrow').exists
    exact hmiss ((by decide : 35 ∣ 420).trans hdiv)
  by_cases h36 : d = 36
  · subst d
    exact Or.inl (band5_top36_le hP ha hn hrow')
  by_cases h37 : d = 37
  · subst d
    exact Or.inl (band5_top_thirtyseven_le hP ha hrow')
  rcases lt_or_ge d 40 with hd40 | hd40
  · exact Or.inl (band5_top_edge_le hP ha hn (by omega) hrow')
  · exact Or.inl (band5_top_le hP ha hn hx hd40 (by omega) hrow'
      (hhalf 22 (by norm_num) (by norm_num)))

end Erdos361
