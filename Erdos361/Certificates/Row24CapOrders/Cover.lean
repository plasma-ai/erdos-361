module

public import Erdos361.Certificates.Row24CapOrders.Rows
import Erdos361.Certificates.Row24CapOrders.Blocks
import Erdos361.Certificates.Row24CapOrders.Sound
import Mathlib.Tactic.NormNum

/-!
# The small orders of the row 24 pair cap

`smallOrders_bound`: at the indices `e = 9, 11, 13`, with the target `3` at `e = 9` and `e - 1`
otherwise, every branch `(C, Π)` of the linear program of the gap-4 pair cap
has objective at most `(5s - 1)/11` on the ramp
`61/140 ≤ s ≤ 4/9`, at each of the three cells of tail ceiling `c` and least scale `a₀`. The
points of `Points` describe each cell at the two ends of the ramp, the blocks of `Blocks` list
every core of each index with the dual certificates of all its branches, and `bound_of_blocks`
applies them.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24CapOrders

/-- Cell A at `s = 61/140`. -/
private theorem pointA0_at : PointAt pointA0 (61 / 140) (23 / 50) (1 / 400) := by
  constructor <;> norm_num [pointA0, max_def]

/-- Cell A at `s = 4/9`. -/
private theorem pointA1_at : PointAt pointA1 (4 / 9) (23 / 50) (1 / 400) := by
  constructor <;> norm_num [pointA1, max_def]

/-- Cell B at `s = 61/140`. -/
private theorem pointB0_at : PointAt pointB0 (61 / 140) (7 / 15) (3 / 400) := by
  constructor <;> norm_num [pointB0, max_def]

/-- Cell B at `s = 4/9`. -/
private theorem pointB1_at : PointAt pointB1 (4 / 9) (7 / 15) (3 / 400) := by
  constructor <;> norm_num [pointB1, max_def]

/-- Cell C at `s = 61/140`. -/
private theorem pointC0_at : PointAt pointC0 (61 / 140) (47 / 100) (9 / 500) := by
  constructor <;> norm_num [pointC0, max_def]

/-- Cell C at `s = 4/9`. -/
private theorem pointC1_at : PointAt pointC1 (4 / 9) (47 / 100) (9 / 500) := by
  constructor <;> norm_num [pointC1, max_def]

/-- **The small orders of the row 24 pair cap.** At the indices `9, 11, 13`, a cutoff
`s ∈ [61/140, 4/9]` and one of the three cells `(c, a₀)`, every branch `(C, Π)` with `0 ∈ C`,
`|C| = (e - 1)/2`, `C` and `Π` disjoint from `b - C` and `0 ∉ Π`, whose nonnegative masses
satisfy the rows `BranchRows`, has `(μ 0 + ∑_{r ∈ Π} μ r)/e ≤ (5s - 1)/11`. -/
theorem smallOrders_bound (e : ℕ) (he : e ∈ ({9, 11, 13} : Finset ℕ)) {s c a₀ : ℝ}
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (hcell : c = 23 / 50 ∧ a₀ = 1 / 400 ∨ c = 7 / 15 ∧ a₀ = 3 / 400 ∨
      c = 47 / 100 ∧ a₀ = 9 / 500)
    (C Q : Finset (ZMod e)) (μ : ZMod e → ℝ) (h0 : (0 : ZMod e) ∈ C) (hcard : 2 * C.card + 1 = e)
    (hC : Disjoint C (C.image fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c))
    (hQ : Disjoint Q (C.image fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c))
    (h0Q : (0 : ZMod e) ∉ Q) (hμ : ∀ r, 0 ≤ μ r)
    (hrows : BranchRows e (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) C Q s c a₀ μ) :
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ (5 * s - 1) / 11 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  have hs : (61 / 140 : ℝ) < 4 / 9 := by norm_num
  rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with rfl | rfl | rfl
  · exact bound_of_blocks (bn := 3) (by decide) pointA0_at pointA1_at hs hs₀ hs₁ blocksA9_cores
      blocksA9_ok h0 hcard hC hQ h0Q hμ hrows
  · exact bound_of_blocks (bn := 10) (by decide) pointA0_at pointA1_at hs hs₀ hs₁
      blocksA11_cores blocksA11_ok h0 hcard hC hQ h0Q hμ hrows
  · exact bound_of_blocks (bn := 12) (by decide) pointA0_at pointA1_at hs hs₀ hs₁
      blocksA13_cores blocksA13_ok h0 hcard hC hQ h0Q hμ hrows
  · exact bound_of_blocks (bn := 3) (by decide) pointB0_at pointB1_at hs hs₀ hs₁ blocksB9_cores
      blocksB9_ok h0 hcard hC hQ h0Q hμ hrows
  · exact bound_of_blocks (bn := 10) (by decide) pointB0_at pointB1_at hs hs₀ hs₁
      blocksB11_cores blocksB11_ok h0 hcard hC hQ h0Q hμ hrows
  · exact bound_of_blocks (bn := 12) (by decide) pointB0_at pointB1_at hs hs₀ hs₁
      blocksB13_cores blocksB13_ok h0 hcard hC hQ h0Q hμ hrows
  · exact bound_of_blocks (bn := 3) (by decide) pointC0_at pointC1_at hs hs₀ hs₁ blocksC9_cores
      blocksC9_ok h0 hcard hC hQ h0Q hμ hrows
  · exact bound_of_blocks (bn := 10) (by decide) pointC0_at pointC1_at hs hs₀ hs₁
      blocksC11_cores blocksC11_ok h0 hcard hC hQ h0Q hμ hrows
  · exact bound_of_blocks (bn := 12) (by decide) pointC0_at pointC1_at hs hs₀ hs₁
      blocksC13_cores blocksC13_ok h0 hcard hC hQ h0Q hμ hrows

end Erdos361.Certificates.Row24CapOrders
