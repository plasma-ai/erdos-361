module

public import Erdos361.Certificates.T7Windows.Checker
public import Erdos361.UpperBound.Rows.T7.LevPrefix

/-!
# The rows of the window-LP cells at 23/60

At the cutoff `s = 23/60` and least scale `a`, a cell cuts the prefix below its offset
`τ(a) = t0 + t1 a` into the windows `r_i = Z_a(h_i)` at the heights `h_i(a) = τ(a) - i a`, for
`0 ≤ i ≤ M`, and the residual prefix `R = P(h_{M+1})`. The shell `q` is the mass above the
offset and `rs = Z_a(s)` is the window at the cutoff. Masses are numbered `m 0 = q`, `m 1 = rs`,
`m 2 = R` and `m (i + 3) = r_i`, so that `P(s) ≤ m 0 + m 2 + ∑_{i ≤ M} m (i + 3)`.

`Row.Holds` states each row: the shell bound, the elementary bound `P(t) ≤ (t - a)₊`, the Lev
prefix `P_Lev` with the ceilings `7/20`, `7/20` and `2/15` at the orders `8`, `9` and `13`,
monotone windows, pair caps at the least scale, and block caps at the period `k x_n`, each under
its gates. A pair or block cap of a certified cell `(C, l)` needs `l ≤ a` and a
tail height at most `C + 3Y/2`, at the period `Y`.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Windows

/-- The offset `τ(a) = t0 + t1 a` of a cell. -/
noncomputable def Cell.offset (c : Cell) (a : ℝ) : ℝ := (c.t0.val : ℝ) + (c.t1.val : ℝ) * a

/-- The height `h_v(a) = τ(a) - v a` of the window `v` of a cell. -/
noncomputable def Cell.height (c : Cell) (a : ℝ) (v : ℕ) : ℝ := c.offset a - v * a

/-- The tail ceiling `C` of the certified cap cell of index `j`. -/
noncomputable def capCeiling (j : ℕ) : ℝ := ((Kernel.capCell j).1.val : ℝ)

/-- The least scale `l` of the certified cap cell of index `j`. -/
noncomputable def capScale (j : ℕ) : ℝ := ((Kernel.capCell j).2.val : ℝ)

/-- The sum `m p + ⋯ + m (p + k - 1)` of `k` consecutive masses. -/
noncomputable def run (m : ℕ → ℝ) (p k : ℕ) : ℝ := ∑ l ∈ Finset.range k, m (p + l)

/-- The gate of a cap class at the scale `a` and the heights `u, v`. -/
def Cap.Gate (a u v : ℝ) : Cap → Prop
  | .trunc j => j < 8 ∧ capScale j ≤ a ∧ u + v ≤ capCeiling j + 3 * a / 2
  | .full7 => True

/-- The cap of a class, as a multiple of the period. -/
noncomputable def Cap.rate : Cap → ℝ
  | .trunc _ => 1 / 2
  | .full7 => 7 / 13

/-- A row of cell `c` at the scale `a` holds for the masses `m`. -/
def Row.Holds (c : Cell) (a : ℝ) (m : ℕ → ℝ) : Row → Prop
  | .shell => m 0 ≤ max (23 / 60 - c.offset a) 0
  | .pos i => m (i + 3) ≤ max (c.height a (i + 1)) 0
  | .posP k => k ≤ c.M + 1 → m 2 + run m (k + 3) (c.M + 1 - k) ≤ max (c.height a (k + 1)) 0
  | .lev k => k ≤ c.M + 1 → 0 < c.height a k →
      m 2 + run m (k + 3) (c.M + 1 - k) ≤ T7.levPrefix (7 / 20) (7 / 20) (2 / 15) (c.height a k)
  | .mono p => 1 ≤ p → m (p + 3) ≤ m (p + 2)
  | .monoTop => c.offset a ≤ 23 / 60 → m 3 ≤ m 1
  | .pair i j cap => 0 ≤ c.height a i → 0 ≤ c.height a j →
      2 * (c.height a i + c.height a j) ≤ 1 + a → cap.Gate a (c.height a i) (c.height a j) →
      m (i + 3) + m (j + 3) ≤ cap.rate * a
  | .pairTop i cap => 0 ≤ c.height a i → 2 * (c.height a i + 23 / 60) ≤ 1 + a →
      cap.Gate a (c.height a i) (23 / 60) → m (i + 3) + m 1 ≤ cap.rate * a
  | .blk k p q j => 2 ≤ k → ¬ 13 ∣ k → 0 ≤ c.height a p → 0 ≤ c.height a q →
      2 * (c.height a p + c.height a q) ≤ 1 + k * a → j < 8 → capScale j ≤ a →
      c.height a p + c.height a q ≤ capCeiling j + 3 * (k * a) / 2 →
      run m (p + 3) k + run m (q + 3) k ≤ k * a / 2

/-- Nonnegative masses of cell `c` at the scale `a` that satisfy every row and total at least
`x`. -/
def Admissible (c : Cell) (a x : ℝ) (m : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ m t) ∧ (∀ r : Row, r.Holds c a m) ∧ x ≤ m 0 + m 2 + run m 3 (c.M + 1)

end Erdos361.Certificates.T7Windows
