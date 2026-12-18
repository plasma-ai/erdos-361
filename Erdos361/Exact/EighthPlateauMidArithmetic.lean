module

public import Erdos361.Exact.EighthPlateauMidBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The second and third Lev parameters on the plateau at three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The eighth block must start at or above the target. For `j = 2`
the sixfold bounds force all their positive parts to vanish. For
`j = 3` the fivefold bounds suffice. -/
theorem eighth_plateau_mid_arithmetic {a s b p u v : ℝ} {j : ℕ}
    (hl : 1 / 9 ≤ a) (hu : a ≤ 1 / 8) (hs : 3 / 8 ≤ s) (hs' : s < 23 / 60)
    (hj : j = 2 ∨ j = 3) (hb : b ≤ s - 2 * a)
    (hw : j * p ≤ b - a) (hw' : b - a ≤ (j + 1) * p)
    (hm : u + v + p = 1 / 12) (hpair : v ≤ a / 4) (htriple : 2 * u + v ≤ a)
    (h8 : 1 ≤ 8 * a + 2 * j * (b - a) - j * (j + 1) * p ∨
      8 * a + (8 - 2 * (j : ℝ)) * (b - a) + j * (j + 1) * p ≤ 1)
    (hbds : EighthDonorBounds a s b p u v j) : False := by
  rcases hj with rfl | rfl <;> norm_num [EighthDonorBounds] at hw hw' h8 hbds
  · rcases h8 with h | h
    · obtain ⟨h₁, h₂, _, h₄⟩ := hbds
      rcases max_choice 0 (1 - 6 * b - (1 + a) / 2 + s) with hN | hN <;>
        rcases max_choice 0 (s - 1 + 5 * a) with hR | hR
      · rcases max_choice 0 (1 - 6 * b - (s - 2 * a)) with hM | hM
        · rcases max_choice 0 (1 - 5 * b - ((1 + a) / 2 - 2 * b)) with hY | hY <;>
            rcases max_choice 0 (1 - 5 * b - s + a) with hT | hT <;> linarith
        · linarith
      all_goals linarith
    · linarith
  · rcases h8 with h | h
    · obtain ⟨_, _, h₃, h₄⟩ := hbds
      have hR : s - 1 + 5 * a ≤ 0 := by linarith
      rw [max_eq_left hR] at h₃ h₄
      rcases max_choice 0 (1 - 5 * b - 2 * a) with hP | hP <;>
        rcases max_choice 0 (1 - 5 * b - ((1 + a) / 2 - 2 * b)) with hY | hY <;>
          rcases max_choice 0 (1 - 5 * b - s + a) with hT | hT <;> linarith
    · linarith

end Erdos361.Reciprocal
