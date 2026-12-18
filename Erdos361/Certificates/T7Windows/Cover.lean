module

public import Erdos361.Certificates.T7Windows.Rows
import Erdos361.Certificates.T7Windows.CellsS1
import Erdos361.Certificates.T7Windows.CellsS2
import Erdos361.Certificates.T7Windows.CellsS3
import Erdos361.Certificates.T7Windows.CellsS4
import Erdos361.Certificates.T7Windows.CellsW1
import Erdos361.Certificates.T7Windows.CellsW2
import Erdos361.Certificates.T7Windows.CellsW3
import Erdos361.Certificates.T7Windows.CellsW4
import Erdos361.Certificates.T7Windows.CellsW5
import Erdos361.Certificates.T7Windows.Sound
import Mathlib.Tactic.NormNum

/-!
# The window-LP cells at 23/60

`windows_bound`: at a least scale `a` in `[1/24, 9/200]`, `[47/1000, 527/10000]`,
`[547/10000, 1/18]`, `[29/500, 1/15]` or `[3/40, 1/12]`, if every cell has admissible masses of
total at least `x`, then `x ≤ 1/12`. These are the window pieces of anchor A2.
`small_bound` is the same on `[1/400, 1/24]`, the window cells of row 4.
The modules `CellsW1` to `CellsS4` check the chains of cells.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Windows

/-- A passing chain bounds every admissible total at the scales it covers. -/
theorem bound_of_chain {start finish : NQ} {cs : List Cell} (hc : chainOK start finish cs = true)
    (hne : cs ≠ []) {a x : ℝ} (hl : (start.val : ℝ) ≤ a) (hr : a ≤ finish.val)
    (hm : ∀ c : Cell, ∃ m, Admissible c a x m) : x ≤ 1 / 12 := by
  obtain ⟨c, -, hok, hlo, hhi⟩ := chain_sound hc hne hl hr
  obtain ⟨m, hm₀, hrows, hx⟩ := hm c
  exact hx.trans (cell_sound hok hlo hhi hm₀ hrows)

/-- The value of an `NQ` literal. -/
private theorem val_mk (n d : ℕ) : ((⟨n, d⟩ : NQ).val : ℝ) = n / (d + 1) := by
  simp [NQ.val, NQ.den]

/-- **The window cells of anchor A2.** At a least scale in one of the five window pieces of
`[1/24, 1/12]`, admissible masses of every cell bound their total by `1/12`. -/
theorem windows_bound {a x : ℝ}
    (ha : 1 / 24 ≤ a ∧ a ≤ 9 / 200 ∨ 47 / 1000 ≤ a ∧ a ≤ 527 / 10000 ∨
      547 / 10000 ≤ a ∧ a ≤ 1 / 18 ∨ 29 / 500 ≤ a ∧ a ≤ 1 / 15 ∨ 3 / 40 ≤ a ∧ a ≤ 1 / 12)
    (hm : ∀ c : Cell, ∃ m, Admissible c a x m) : x ≤ 1 / 12 := by
  rcases ha with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact bound_of_chain cells_w1_ok (by unfold cells_w1; exact List.cons_ne_nil _ _)
      (by rw [val_mk]; norm_num; linarith) (by rw [val_mk]; norm_num; linarith) hm
  · exact bound_of_chain cells_w2_ok (by unfold cells_w2; exact List.cons_ne_nil _ _)
      (by rw [val_mk]; norm_num; linarith) (by rw [val_mk]; norm_num; linarith) hm
  · exact bound_of_chain cells_w3_ok (by unfold cells_w3; exact List.cons_ne_nil _ _)
      (by rw [val_mk]; norm_num; linarith) (by rw [val_mk]; norm_num; linarith) hm
  · exact bound_of_chain cells_w4_ok (by unfold cells_w4; exact List.cons_ne_nil _ _)
      (by rw [val_mk]; norm_num; linarith) (by rw [val_mk]; norm_num; linarith) hm
  · exact bound_of_chain cells_w5_ok (by unfold cells_w5; exact List.cons_ne_nil _ _)
      (by rw [val_mk]; norm_num; linarith) (by rw [val_mk]; norm_num; linarith) hm

/-- **The window cells of row 4.** At a least scale in `[1/400, 1/24]`, admissible masses of
every cell bound their total by `1/12`. -/
theorem small_bound {a x : ℝ} (ha₀ : 1 / 400 ≤ a) (ha₁ : a ≤ 1 / 24)
    (hm : ∀ c : Cell, ∃ m, Admissible c a x m) : x ≤ 1 / 12 := by
  rcases le_total a (1 / 200) with h₁ | h₁
  · exact bound_of_chain cells_s1_ok (by unfold cells_s1; exact List.cons_ne_nil _ _)
      (by rw [val_mk]; norm_num; linarith) (by rw [val_mk]; norm_num; linarith) hm
  rcases le_total a (1 / 100) with h₂ | h₂
  · exact bound_of_chain cells_s2_ok (by unfold cells_s2; exact List.cons_ne_nil _ _)
      (by rw [val_mk]; norm_num; linarith) (by rw [val_mk]; norm_num; linarith) hm
  rcases le_total a (1 / 40) with h₃ | h₃
  · exact bound_of_chain cells_s3_ok (by unfold cells_s3; exact List.cons_ne_nil _ _)
      (by rw [val_mk]; norm_num; linarith) (by rw [val_mk]; norm_num; linarith) hm
  · exact bound_of_chain cells_s4_ok (by unfold cells_s4; exact List.cons_ne_nil _ _)
      (by rw [val_mk]; norm_num; linarith) (by rw [val_mk]; norm_num; linarith) hm

end Erdos361.Certificates.T7Windows
