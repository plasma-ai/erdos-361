module

public import Erdos361.Exact.TenRiseData
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Mathlib.Tactic.Linarith

/-!
# Projected windows at the start of the order-ten ramp

Keep window masses in units of the original profile. A word lists the
indices following the required first copy of the terminal window.
-/

@[expose] public section

namespace Erdos361.Reciprocal

structure TenRiseScale (P : ℝ → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  mass : P (921 / 3080) = 3 / 56
  zero : ∀ t : ℝ, t ≤ a → P t = 0
  mono : Monotone (windowMass P a)
  proj : TenRiseProjection P a

noncomputable def tenRiseZ (P : ℝ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  windowMass P a (921 / 3080 - (i : ℝ) * a)

variable {P : ℝ → ℝ} {a : ℝ}

theorem TenRiseScale.word (h : TenRiseScale P a) (t : List ℕ)
    (hw : 921 / 3080 + (t.map (fun i : ℕ => 921 / 3080 - (i : ℝ) * a)).sum ≤ 1 + a)
    (ht : ∀ i ∈ t, (i : ℝ) * a ≤ 921 / 3080) :
    tenRiseZ P a 0 + (t.map (tenRiseZ P a)).sum ≤ a := by
  have hb (z : ℝ) (hz : z ∈ t.map (fun i : ℕ => 921 / 3080 - (i : ℝ) * a)) :
      0 ≤ z ∧ z ≤ 921 / 3080 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact ⟨sub_nonneg.mpr (ht i hi), sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) h.pos.le)⟩
  have hsum := h.proj _ hb hw
  rw [List.map_map] at hsum
  rw [tenRiseZ, windowMass, Nat.cast_zero, zero_mul, sub_zero]
  exact hsum

theorem TenRiseScale.dec (h : TenRiseScale P a) {i j : ℕ} (hij : i ≤ j) :
    tenRiseZ P a j ≤ tenRiseZ P a i :=
  h.mono (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) h.pos.le) _)

theorem TenRiseScale.total (h : TenRiseScale P a) (k : ℕ) (hk : 921 / 3080 ≤ (k + 1 : ℝ) * a) :
    ∑ i ∈ Finset.range k, tenRiseZ P a i = 3 / 56 := by
  unfold tenRiseZ
  rw [T3.sum_windowMass_range, h.zero (921 / 3080 - k * a) (by linarith), sub_zero, h.mass]

end Erdos361.Reciprocal
