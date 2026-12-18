module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

public section

namespace Erdos361

/-- A frequency refinement that gains at least `δ` in energy at each bad list
reaches a good list in at most `⌈1 / δ⌉₊` steps when the energy is bounded by one. -/
theorem exists_short_refinement {ι : Type*} (energy : List ι → ℝ) (good : List ι → Prop)
    {δ : ℝ} (hδ : 0 < δ) (hzero : 0 ≤ energy []) (hbound : ∀ l, energy l ≤ 1)
    (hstep : ∀ l, ¬ good l → ∃ r, energy l + δ ≤ energy (r :: l)) :
    ∃ l, l.length ≤ ⌈1 / δ⌉₊ ∧ good l := by
  by_contra h
  have hbad (l : List ι) (hl : l.length ≤ ⌈1 / δ⌉₊) : ¬ good l :=
    fun hg => h ⟨l, hl, hg⟩
  have grow (k : ℕ) (hk : k ≤ ⌈1 / δ⌉₊ + 1) :
      ∃ l : List ι, l.length = k ∧ (k : ℝ) * δ ≤ energy l := by
    induction k with
    | zero => exact ⟨[], rfl, by simpa using hzero⟩
    | succ k ih =>
      obtain ⟨l, hl, henergy⟩ := ih (by omega)
      obtain ⟨r, hr⟩ := hstep l (hbad l (by omega))
      refine ⟨r :: l, by simp [hl], ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left henergy δ).trans hr
  obtain ⟨l, _, henergy⟩ := grow _ (le_refl (⌈1 / δ⌉₊ + 1))
  have hceil := (div_le_iff₀ hδ).mp (Nat.le_ceil (1 / δ))
  rw [Nat.cast_add_one, add_mul, one_mul] at henergy
  linarith [hbound l]

end Erdos361
