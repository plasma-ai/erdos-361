module

public import Erdos361.Certificates.Row6Small.Rows
import Erdos361.Certificates.Row6Small.Cells
import Erdos361.Certificates.Row6Small.Sound
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The row 6 small-scale cover

The 140 checked cells tile the least scales `[1/200, 1/24]`, so at every such scale the rows of
the small-scale cells bound `P(37/84)` by `3/28`. -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

/-- A passing chain from `reach` contains a cell at every scale from `reach` to `1/24`. -/
private theorem exists_cell_of_chainOK :
    ∀ (cs : List Cell) (reach : NQ), chainOK reach cs = true → cs ≠ [] →
      ∀ a : ℝ, (reach.val : ℝ) ≤ a → a ≤ 1 / 24 →
        ∃ c ∈ cs, (c.lo.val : ℝ) ≤ a ∧ a ≤ c.hi.val
  | [], _, _, hne, _, _, _ => absurd rfl hne
  | c :: cs, reach, h, _, a, ha₀, ha₁ => by
    simp only [chainOK, Bool.and_eq_true, NQ.le_iff] at h
    obtain ⟨⟨hlo, hlo'⟩, hcs⟩ := h
    have hreach : (c.lo.val : ℝ) = reach.val := by exact_mod_cast le_antisymm hlo hlo'
    by_cases hc : a ≤ c.hi.val
    · exact ⟨c, List.mem_cons_self .., hreach ▸ ha₀, hc⟩
    · have hc' : (c.hi.val : ℝ) < a := lt_of_not_ge hc
      cases cs with
      | nil =>
        simp only [chainOK, Bool.and_eq_true, NQ.le_iff] at hcs
        have h₁ : ((NQ.ofFrac 1 24).val : ℝ) ≤ c.hi.val := by exact_mod_cast hcs.1
        rw [NQ.val_ofFrac 1 (by norm_num)] at h₁
        push_cast at h₁
        linarith
      | cons c' cs =>
        obtain ⟨c'', hmem, hc''⟩ :=
          exists_cell_of_chainOK (c' :: cs) c.hi hcs (List.cons_ne_nil _ _) a hc'.le ha₁
        exact ⟨c'', List.mem_cons_of_mem _ hmem, hc''⟩

/-- **The small-scale cover.** At every least scale `a ∈ [1/200, 1/24]`, the rows of the
small-scale cells bound `P(37/84)` by `3/28`. -/
theorem profile_le_of_smallRows {a : ℝ} (ha₀ : 1 / 200 ≤ a) (ha₁ : a ≤ 1 / 24) {P : ℝ → ℝ}
    (h : SmallRows a P) : P (37 / 84) ≤ 3 / 28 := by
  have hstart : (((⟨1, 199⟩ : NQ).val : ℚ) : ℝ) = 1 / 200 := by norm_num [NQ.val, NQ.den]
  obtain ⟨c, hc, hlo, hhi⟩ := exists_cell_of_chainOK cells ⟨1, 199⟩ cells_chain
    (by simp [cells, cells0]) a (hstart ▸ ha₀) ha₁
  exact cellOK_sound (List.all_eq_true.mp cells_ok c hc) (by linarith) hlo hhi h

end Erdos361.Certificates.Row6Small
