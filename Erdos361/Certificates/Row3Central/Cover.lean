module

public import Erdos361.Certificates.Row3Central.Leaves
public import Erdos361.Certificates.Row3Central.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The central grid of row 3: the cover

The 50 leaves chain from `91/1650` to `67/1100`: seven are empty and 43 are covered with at most
`218` groups. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Central

/-- **The central grid.** Every scale `a ∈ [91/1650, 67/1100]` lies in a leaf `[l, r]` that is
empty or covered. -/
theorem central_cover (a : ℝ) (ha : 91 / 1650 ≤ a) (ha' : a ≤ 67 / 1100) :
    ∃ L : Leaf, (L.l.val : ℝ) ≤ a ∧ a ≤ L.r.val ∧
      (EmptyHolds L.l.val L.r.val ∨ CoverHolds L) := by
  have hlow : (((⟨91, 1649⟩ : NQ).val : ℚ) : ℝ) = 91 / 1650 := by rw [val_frac]; norm_num
  have hhigh : (((⟨67, 1099⟩ : NQ).val : ℚ) : ℝ) = 67 / 1100 := by rw [val_frac]; norm_num
  rcases ha.lt_or_eq with ha | rfl
  · obtain ⟨L, hL, hlr⟩ := chainOK_sound leaves _ _ chain_ok a (by rw [hlow]; exact ha)
      (by rw [hhigh]; exact ha')
    exact ⟨L, hlr.1, hlr.2, leafOK_sound (leaves_ok L hL)⟩
  · obtain ⟨h₁, h₂⟩ := chainOK_head (L := leaf0) chain_ok
    have h₁' : ((leaf0.l.val : ℚ) : ℝ) = 91 / 1650 := by rw [h₁]; exact hlow
    have h₂' : ((leaf0.l.val : ℚ) : ℝ) ≤ leaf0.r.val := by exact_mod_cast h₂
    exact ⟨leaf0, h₁'.le, by linarith, leafOK_sound leaf0_ok⟩

end Erdos361.Certificates.Row3Central
