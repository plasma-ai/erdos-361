module

public import Erdos361.Exact.OuterProfileData
import Erdos361.UpperBound.Outer.LowBands.Band5LevRows
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Filling the upper half of the nonzero class -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {k e : ℕ}

/-- The nonzero class is a unit, so the target is a fixed positive
multiple of that class after passing to the ultrafilter. -/
theorem outer_two_multiplier [NeZero e] {u : ZMod e} (hu : IsUnit u)
    (hn : ∀ᶠ n : ℕ in U, ¬ e ∣ n) :
    ∃ l : ℕ, 1 ≤ l ∧ l < e ∧ ∀ᶠ n : ℕ in U, (n : ZMod e) = l • u := by
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  let l := (b * u⁻¹).val
  have heq : l • u = b := by
    rw [nsmul_eq_mul, show (l : ZMod e) = b * u⁻¹ from ZMod.natCast_zmod_val _,
      mul_assoc, ZMod.inv_mul_of_unit u hu, mul_one]
  refine ⟨l, ?_, ZMod.val_lt _, hb.mono fun _ h => h.trans heq.symm⟩
  obtain ⟨n, hd, he⟩ := (hn.and hb).exists
  by_contra! h
  apply hd
  rw [← ZMod.natCast_eq_zero_iff n e, he, ← heq, show l = 0 by omega, zero_smul]

/-- An absent double places the entire nonzero class above half
the cutoff. Equality then fills its span. For three or more copies
that span is wide enough for the translated Lev interval. -/
theorem outer_two_fill [NeZero e] {u : ZMod e} {μ lam : ZMod e → ℝ} {l : ℕ}
    (D : OuterProfileData U S P a s k) (he : k + 2 ≤ e) (hu : IsUnit u)
    (hrow : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧ ¬ e ∣ n ∧
      rowResidues (S n) e ⌊s * n⌋₊ = {0, u})
    (hL : LabelProfile U S s e μ lam) (hl : 3 ≤ l)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = l • u)
    (hls : l * s < 1) (hμ : μ u = s / 2) : False := by
  have hs : 0 < s := lt_trans (by positivity) D.hl
  have he0 : 0 < e := by omega
  have hu₀ : u ≠ 0 := by
    obtain ⟨n, ⟨-, hn, -⟩, ht⟩ := (hrow.and hb).exists
    intro h
    exact hn ((ZMod.natCast_eq_zero_iff n e).mp (by rw [ht, h, smul_zero]))
  have hdouble : u + u ∉ ({0, u} : Finset (ZMod e)) := by
    intro hin
    rw [Finset.mem_insert, Finset.mem_singleton] at hin
    rcases hin with h | h
    · have htwo : ((2 : ℕ) : ZMod e) = 0 := hu.mul_left_cancel (by
        rw [Nat.cast_ofNat, mul_two, h, mul_zero])
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp htwo)
      have := D.hk
      omega
    · exact hu₀ (by simpa using h)
  have hA := hrow.mono fun _ h => h.2.2
  have hμ₀ : 0 < μ u := by linarith
  have hclos := closure_cost_le D.hP he0 hs.le hL hA ![u, u]
    (fun i => by fin_cases i <;> simp) (by simpa [Fin.sum_univ_two] using hdouble)
  have hκ : labelCostScale s μ lam u = lam u := ite_eq_left hμ₀
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hκ] at hclos
  have hwide (w : ℝ) (hw : μ u ≤ w) (hw' : w ≤ s / 2) :
      a < ((l : ℝ) - 4) * w + 4 * μ u := by
    rw [show w = s / 2 by linarith, hμ]
    have hl' : (3 : ℝ) ≤ l := by exact_mod_cast hl
    linarith [D.hs, mul_le_mul_of_nonneg_right hl' hs.le]
  have ht := spanDensePackingLevRow_of_profile D.hP he0 hs.le (hrow.mono fun _ h => h.1)
    hL hA hb hμ₀ (by linarith : s - lam u ≤ s / 2) (by linarith)
    (show 2 ≤ l by omega) hwide [] (by simp) (by simp)
  simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, add_zero, hμ] at ht
  linarith

end Erdos361.Reciprocal
