module

public import Erdos361.Exact.TenProfileDefs
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Mathlib.Tactic.Linarith

/-!
# Projected windows for the order-ten count

Keep window masses in units of the original profile. A word lists the
indices following the required first copy of the terminal window.
-/

@[expose] public section

namespace Erdos361.Reciprocal

structure TenScale (P : ℝ → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  mass : P (3 / 10) = 3 / 55
  zero : ∀ t : ℝ, t ≤ a → P t = 0
  mono : Monotone (windowMass P a)
  proj : TenProjection P a

noncomputable def tenZ (P : ℝ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  windowMass P a (3 / 10 - (i : ℝ) * a)

variable {P : ℝ → ℝ} {a : ℝ}

theorem TenScale.word (h : TenScale P a) (t : List ℕ)
    (hw : 3 / 10 + (t.map (fun i : ℕ => 3 / 10 - (i : ℝ) * a)).sum ≤ 1 + a)
    (ht : ∀ i ∈ t, (i : ℝ) * a ≤ 3 / 10) :
    tenZ P a 0 + (t.map (tenZ P a)).sum ≤ a := by
  have hb (z : ℝ) (hz : z ∈ t.map (fun i : ℕ => 3 / 10 - (i : ℝ) * a)) :
      0 ≤ z ∧ z ≤ 3 / 10 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact ⟨sub_nonneg.mpr (ht i hi), sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) h.pos.le)⟩
  have hsum := h.proj _ hb hw
  rw [List.map_map] at hsum
  rw [tenZ, windowMass, Nat.cast_zero, zero_mul, sub_zero]
  exact hsum

theorem TenScale.dec (h : TenScale P a) {i j : ℕ} (hij : i ≤ j) :
    tenZ P a j ≤ tenZ P a i :=
  h.mono (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) h.pos.le) _)

theorem TenScale.total (h : TenScale P a) (k : ℕ) (hk : 3 / 10 ≤ (k + 1 : ℝ) * a) :
    ∑ i ∈ Finset.range k, tenZ P a i = 3 / 55 := by
  unfold tenZ
  rw [T3.sum_windowMass_range, h.zero (3 / 10 - k * a) (by linarith), sub_zero, h.mass]

end Erdos361.Reciprocal
