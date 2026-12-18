module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.General.ShortDonor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The full odd progression at seven thirtieths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- When every prefix member is odd, the total mass exhausts the
available odd sites from the minimum through the cutoff. -/
theorem fourth_trim_odd {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (ha : a = 1 / 6)
    (hm : P (7 / 30) = 1 / 30)
    (hodd : ∀ᶠ n in U, ∀ z ∈ prefixMembers (S n) ⌊(7 / 30 : ℝ) * n⌋₊, (z : ZMod 2) = 1) :
    ∃ μ lam : ZMod 2 → ℝ, LabelProfile U S (7 / 30) 2 μ lam ∧
      μ 1 = 7 / 30 - 1 / 6 ∧ lam 1 = 1 / 6 := by
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 7 / 30) (by norm_num) 2
  have hzero : μ 0 = 0 := by
    refine le_antisymm ?_ (labelMass_nonneg hL 0)
    by_contra! h
    obtain ⟨y, hy, _⟩ := hL.least 0 h
    obtain ⟨n, hn, hmem, _⟩ := (hodd.and hy).exists
    obtain ⟨h₁, h₂, hS, hr⟩ := mem_labelMembers.mp hmem
    have := hn (y n) (mem_prefixMembers.mpr ⟨⟨h₁, h₂⟩, hS⟩)
    exact zero_ne_one (hr.symm.trans this)
  have hsum := sum_labelMass hP.toIsProfile hL
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, hzero, zero_add, hm] at hsum
  norm_num at hsum
  obtain ⟨hpack, hleast⟩ := labelPacking (by decide) hP (by norm_num) hL (r := 1) (by linarith)
  exact ⟨μ, lam, hL, by linarith, by linarith⟩

end Erdos361.Reciprocal
